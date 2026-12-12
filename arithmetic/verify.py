"""Check the manuscript index, release records and exact Python certificates.

Run with python -I -B verify.py. Validation always requires both recorded
JSON files, even in --index-only and --only modes. Only --write-record creates
new baselines, after a successful full run. The unsigned records check
consistency. They do not authenticate the source or prove the analytic steps.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise RuntimeError("The verifier requires Python assertions enabled.")

ROOT = Path(__file__).resolve().parent
SOURCES = ("paper.tex", "proof_index.py", "verify.py", "results.csv", "requirements.txt",
           "certs/_kernel.py")
GUARD_ERROR = "RuntimeError: Certificates require Python assertions enabled (do not pass -O)."


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def source_hashes(root: Path) -> dict[str, str]:
    """Hash source bytes with CRLF replaced by LF. Preserve all other bytes."""
    names = list(SOURCES)
    if (root / "test_verify.py").is_file():
        names.append("test_verify.py")
    for file in sorted((root / "certs").glob("*.py")):
        if file.name.startswith("cert_"):
            names.append(f"certs/{file.name}")
        elif file.name != "_kernel.py":
            raise ValueError(f"Unexpected Python file in certs/: {file.name}")
    return {name: sha256((root / name).read_bytes().replace(b"\r\n", b"\n")) for name in names}


def canonical(value) -> bytes:
    """Stable, type-sensitive JSON encoding for comparisons and digests."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")


def unique_keys(pairs: list[tuple]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def forbidden_number(text: str):
    raise ValueError(f"Noninteger JSON number: {text}")


def read_object(text: str) -> dict:
    obj = json.loads(text, object_pairs_hook=unique_keys, parse_float=forbidden_number,
                     parse_constant=forbidden_number)
    if not isinstance(obj, dict):
        raise ValueError("Expected a JSON object")
    return obj


def check_domains(name: str, rows, labels: set[str]) -> None:
    if not isinstance(rows, list) or not rows:
        raise ValueError(f"Missing DOMAIN rows for {name}")
    seen = set()
    for i, row in enumerate(rows, 1):
        if (not isinstance(row, dict) or len(row) < 2
                or not isinstance(row.get("test"), str) or not row["test"].strip()):
            raise ValueError(f"Malformed DOMAIN row {i} for {name}")
        encoded = canonical(row)
        if encoded in seen:
            raise ValueError(f"Repeated DOMAIN row {i} for {name}")
        seen.add(encoded)
        # Test identifiers are descriptive. Only explicit label fields denote TeX keys.
        refs = row.get("labels", [])
        if not isinstance(refs, list):
            raise ValueError(f"Expected an array of labels in {name}, row {i}")
        for key in [*refs, *(row[k] for k in ("label", "ref") if k in row)]:
            if not isinstance(key, str) or key not in labels:
                raise ValueError(f"Unknown DOMAIN reference {key!r} in {name}, row {i}")


def require_equal(actual, expected, description: str) -> None:
    if canonical(actual) != canonical(expected):
        raise ValueError(f"Mismatch: {description}")


def make_record(summary: dict, sources: dict, outputs: dict, domains: dict) -> dict:
    certificates = {}
    for name, rows in domains.items():
        output = outputs[name]
        if not isinstance(output, str) or not output.strip():
            raise ValueError(f"Missing output for {name}")
        certificates[name] = {
            "sha256": sources[f"certs/{name}"],
            "domain_count": len(rows),
            "output": output,
            "output_sha256": sha256(output.encode("utf-8")),
        }
    return {"format": 1, "summary": summary, "sources": sources, "certificates": certificates,
            "domains_sha256": sha256(canonical(domains)),
            "total_domains": sum(len(rows) for rows in domains.values())}


def check_record(record, domains, summary, sources, names, labels):
    entries = record.get("certificates")
    if not isinstance(entries, dict) or set(entries) != set(names) or set(domains) != set(names):
        raise ValueError("Certificate names must agree exactly in both records and the source tree")
    outputs = {}
    for name in names:
        check_domains(name, domains[name], labels)
        if not isinstance(entries[name], dict):
            raise ValueError(f"Invalid record for {name}")
        outputs[name] = entries[name].get("output")
    expected = make_record(summary, sources, outputs, domains)
    if record.keys() != expected.keys():
        raise ValueError("Invalid top-level record fields")
    for key in expected:
        require_equal(record[key], expected[key], f"record.json field {key}")


def static_audit(file: Path) -> None:
    """Check explicit guards, numeric literals, constructors and banned imports."""
    tree = ast.parse(file.read_text("utf-8"))
    guarded = any(
        (isinstance(n, ast.If) and ast.unparse(n.test) == "not __debug__"
         and isinstance(n.body[0], ast.Raise))
        or (isinstance(n, ast.Expr) and ast.unparse(n.value) == "require_assertions()")
        for n in tree.body)
    if not guarded:
        raise ValueError(f"Missing module-level assertion guard in {file.name}")
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise ValueError(f"Inexact numeric literal at {file.name}:{node.lineno}")
        if isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", ""))
            if name in ("float", "Float", "complex"):
                raise ValueError(f"Inexact constructor {name} at {file.name}:{node.lineno}")
        imports = []
        if isinstance(node, ast.Import):
            imports = [alias.name for alias in node.names]
        elif isinstance(node, ast.ImportFrom) and node.module:
            imports = [node.module]
        for module in imports:
            if module.split(".")[0] in ("numpy", "scipy", "mpmath"):
                raise ValueError(f"Forbidden import {module} at {file.name}:{node.lineno}")


def invoke(path: Path, optimized: bool) -> subprocess.CompletedProcess:
    flags = ["-O"] if optimized else []
    return subprocess.run(
        [sys.executable, "-I", "-B", "-X", "utf8", *flags, str(path), "--domains"],
        cwd=path.parent, capture_output=True, encoding="utf-8", check=False,
    )


def run_certificate(path: Path) -> tuple[str, list[dict]]:
    guard = invoke(path, optimized=True)
    if guard.returncode == 0 or guard.stdout or guard.stderr.strip().splitlines()[-1:] != [GUARD_ERROR]:
        raise RuntimeError(f"{path.name} failed the -O guard test (exit {guard.returncode}):\n"
                           f"{guard.stdout[-1500:]}\n{guard.stderr[-1500:]}")
    live = invoke(path, optimized=False)
    if live.returncode or live.stderr:
        raise RuntimeError(f"{path.name} failed (exit {live.returncode}):\n"
                           f"{live.stdout[-3000:]}\n{live.stderr[-3000:]}")
    output, domains = [], []
    for line in live.stdout.splitlines():
        if line.startswith("DOMAIN "):
            domains.append(read_object(line[7:]))
        else:
            output.append(line)
    return "\n".join(output), domains


def write_records(root: Path, record: dict, domains: dict) -> None:
    # Stage both files locally. An interrupted replacement is detected by the digest.
    with tempfile.TemporaryDirectory(dir=root) as temp:
        for name, obj in (("domains.json", domains), ("record.json", record)):
            data = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
            (Path(temp) / name).write_bytes(data.encode("ascii"))
        for name in ("domains.json", "record.json"):
            (Path(temp) / name).replace(root / name)


def verify(args) -> None:
    names = sorted(path.name for path in (ROOT / "certs").glob("cert_*.py"))
    if args.only is not None and args.only not in names:
        raise ValueError(f"Unknown certificate: {args.only}")
    sources = source_hashes(ROOT)
    if not args.write_record:
        record = read_object((ROOT / "record.json").read_text("utf-8"))
        domains = read_object((ROOT / "domains.json").read_text("utf-8"))
        require_equal(record.get("sources"), sources, "source filenames or SHA-256 digests")
    index = runpy.run_path(str(ROOT / "proof_index.py"))
    summary, labels = index["inspect"](ROOT, args.aux)
    for name in ["_kernel.py", *names]:
        static_audit(ROOT / "certs" / name)
    print("Proof index", json.dumps(summary, sort_keys=True), flush=True)
    if args.write_record:
        print("Generating new baselines. Previous records are not being validated.", flush=True)
    else:
        check_record(record, domains, summary, sources, names, labels)
        print(f"Both records match the source inventory and {record['total_domains']} stored rows.")
    if args.index_only:
        print("Index and static checks passed. No certificates executed.")
        return

    selected = [args.only] if args.only else names
    outputs, live_domains = {}, {}
    for i, name in enumerate(selected, 1):
        print(f"[{i}/{len(selected)}] {name}", flush=True)
        start = time.monotonic()
        output, rows = run_certificate(ROOT / "certs" / name)
        check_domains(name, rows, labels)
        if not args.write_record:
            require_equal(output, record["certificates"][name]["output"], f"{name} live output")
            require_equal(rows, domains[name], f"{name} live DOMAIN rows")
        outputs[name], live_domains[name] = output, rows
        if args.domains:
            for row in rows:
                print("DOMAIN " + json.dumps(row, sort_keys=True))
        print(f"    OK ({len(rows)} rows, {time.monotonic() - start:.1f}s)", flush=True)
    require_equal(source_hashes(ROOT), sources, "sources changed during execution")
    if args.write_record:
        record = make_record(summary, sources, outputs, live_domains)
        check_record(record, live_domains, summary, sources, names, labels)
        write_records(ROOT, record, live_domains)
        print("Wrote domains.json and record.json.")
    total = sum(len(rows) for rows in live_domains.values())
    print(f"{len(selected)} of {len(names)} certificates passed live ({total} DOMAIN rows).")
    print("The analytical arguments require independent review.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--index-only", action="store_true", help="Check records and sources without live execution")
    group.add_argument("--only", metavar="NAME.py", help="Check all records, then run only this module")
    group.add_argument("--write-record", action="store_true", help="Replace both baselines after a full live run")
    parser.add_argument("--domains", action="store_true", help="Print all live DOMAIN rows")
    parser.add_argument("--aux", type=Path, help="Also check result numbers against this LaTeX auxiliary file")
    args = parser.parse_args()
    if args.index_only and args.domains:
        parser.error("--domains requires live execution")
    if sys.platform == "win32":
        import ctypes
        kernel = ctypes.windll.kernel32
        # Inherited by certificate processes. Suppress critical-error and crash dialogs.
        kernel.SetErrorMode(kernel.GetErrorMode() | 0x0001 | 0x0002)
    try:
        verify(args)
    except (ValueError, OSError, RuntimeError, SyntaxError) as exc:
        parser.exit(1, f"Verification failed: {exc}\n")


if __name__ == "__main__":
    main()

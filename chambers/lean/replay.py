"""Rebuild and audit the Lean chamber development in a temporary directory.

In the pinned upstream checkout, after building the prerequisites, run
    lake env python3 /path/to/replay.py --fresh --report checked.txt
The report contains types, hypotheses and the fresh checker status.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

REV = "6d37592575d94f88fe62dfdfc4c5bff25506a7fd"
UPSTREAM = "e09d5459f6bf2f1d3ddbdad6958c6bb95a84da69fa932c69b283b69b8e3f6f12"
HERE = Path(__file__).resolve().parent
ROOT = "Audit261"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def digest(base, names):
    h = hashlib.sha256()
    for name in names:
        data = (base / name).read_bytes().replace(b"\r\n", b"\n")
        h.update(name.encode() + b"\0" + data + b"\0")
    return h.hexdigest()


def run(cmd, **kwargs):
    s = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding="utf-8", **kwargs)
    if s.returncode:
        raise RuntimeError(f"Command {cmd} returned {s.returncode}\n{s.stdout}")
    return s.stdout


def upstream():
    base = Path.cwd()
    files = ["FourCycles.lean", "Coefficients.lean", "Solution.lean",
             "lean-toolchain", "lakefile.toml", "lake-manifest.json"]
    files += sorted(p.relative_to(base).as_posix() for p in (base / "FourCycles").rglob("*.lean"))
    if digest(base, files) != UPSTREAM:
        raise SystemExit("The sources or manifest differ from the pinned revision " + REV)
    version = run(["lean", "--version"]).strip()
    if "version 4.35.0," not in version:
        raise SystemExit("Use the pinned upstream Lake environment")
    return version


def modules():
    pending, deps = [ROOT], {}
    while pending:
        m = pending.pop()
        if m in deps:
            continue
        if not re.fullmatch(r"[A-Za-z0-9_]+261", m):
            raise ValueError("Unexpected local module " + m)
        data = (HERE / (m + ".lean")).read_text("utf8")
        for token in ("sorry", "admit", "axiom", "sorryAx", "unsafe", "native_decide", "skipKernelTC"):
            if re.search(r"\b" + token + r"\b", data):
                raise ValueError(f"Forbidden token {token} in {m}")
        imports = re.findall(r"^(?:public +)?import +(\S+)", data, re.M)
        deps[m] = [name for name in imports if name.endswith("261")]
        pending.extend(deps[m])
    return deps


def check(out, src):
    pattern = (r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]"
               r"|does not depend on any axioms)")
    found = {}
    for name, dep in re.findall(pattern, out, re.M):
        axioms = {x.strip() for x in dep.split(",") if x.strip()}
        if name in found or axioms - ALLOWED:
            raise ValueError((name, axioms))
        found[name] = axioms
    expected = set(re.findall(r"^#print axioms (\S+)", src, re.M))
    if not expected or expected != set(found):
        raise ValueError(expected ^ set(found))
    count = re.search(r"Checked \d+ declarations including \d+ theorems from \d+ modules.", out)
    if count is None:
        raise ValueError("Missing declaration inventory")
    return count[0]


def compile_one(m, work, env, cache):
    target = work / (m + ".olean")
    if cache is not None:
        obj = cache.with_suffix(".olean")
        receipt = cache.with_suffix(".sha256")
        if obj.exists() and receipt.exists():
            got = hashlib.sha256(obj.read_bytes()).hexdigest()
            if got == receipt.read_text("ascii"):
                shutil.copyfile(obj, target)
                return "", True
    output = run(["lean", "-o", target.name, m + ".lean"], env=env, cwd=work)
    if cache is not None and not target.with_suffix(".olean.private").exists():
        shutil.copyfile(target, obj)
        receipt.write_text(hashlib.sha256(target.read_bytes()).hexdigest(), "ascii")
    return output, False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--cache", type=Path, help="Optional dedicated, trusted local build cache")
    parser.add_argument("-j", type=int, default=2)
    args = parser.parse_args()
    if args.report and args.report.exists():
        parser.error(f"Report exists already {args.report}")
    if args.cache:
        args.cache.mkdir(exist_ok=True, parents=True)
    version = upstream()
    env = os.environ.copy()
    lake = [os.path.abspath(x) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
    if not lake:
        parser.error("Use lake env")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([tmp] + lake)
        shutil.copyfile("lean-toolchain", work / "lean-toolchain")
        dep = modules()
        inputs = sorted([name + ".lean" for name in dep] + ["replay.py"])
        for name in inputs:
            shutil.copyfile(HERE / name, work / name)
        header = (f"{version}\nUpstream revision {REV}\nUpstream SHA-256 {UPSTREAM}\n"
                  f"Local SHA-256 {digest(work, inputs)}\n{len(dep)} local modules, including the audit.\n")
        print(header, end="", flush=True)
        plan = TopologicalSorter(dep)
        plan.prepare()
        running = {}
        keys = {}
        reused = 0
        with ThreadPoolExecutor(args.j) as pool:
            while plan.is_active():
                for m in plan.get_ready():
                    data = [version, UPSTREAM, digest(work, [m + ".lean", "replay.py"])]
                    data.extend(keys[k] for k in dep[m])
                    keys[m] = hashlib.sha256("\n".join(data).encode("utf-8")).hexdigest()
                    cache = args.cache / keys[m] if args.cache and m != ROOT else None
                    running[pool.submit(compile_one, m, work, env, cache)] = m
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for job in done:
                    m = running.pop(job)
                    output, hit = job.result()
                    reused += int(hit)
                    print(m, flush=True)
                    if m == ROOT:
                        report = output
                    elif output.strip():
                        print(output, flush=True)
                    plan.done(m)
        header += f"Compiled {len(dep) - reused} modules. Reused {reused} local modules.\n"
        summary = check(report, (work / (ROOT + ".lean")).read_text("utf-8"))
        print(summary, flush=True)
        if args.fresh and args.report:
            interim = args.report.with_suffix(".compiled.txt")
            with interim.open("x", encoding="utf-8", newline="\n") as dst:
                dst.write(header + "Compilation and axiom audit passed. Fresh kernel replay pending.\n\n" + report)
        if args.fresh:
            print("Fresh kernel replay in progress", flush=True)
            run(["leanchecker", "--fresh", ROOT], cwd=tmp, env=env)
            result = "leanchecker --fresh Audit261 passed."
        else:
            result = "Fresh kernel replay was omitted."
        print(result, flush=True)
        if args.report:
            with args.report.open("x", encoding="utf-8", newline="\n") as dst:
                dst.write(header + result + "\n\n" + report)


if __name__ == "__main__":
    main()

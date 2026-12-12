"""Check the literal structure and explicit dependencies of paper.tex.

This is a parser for the conventions of this manuscript. It does not expand
arbitrary TeX macros or detect unstated mathematical dependencies. Run
verify.py --index-only to check the index against the release record as well.
"""
from __future__ import annotations

import argparse
import ast
import csv
import json
import re
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent
RESULTS = ("theorem", "proposition", "lemma", "corollary")
SHARED = RESULTS + ("convention", "remark", "definition")
DEFERRED = {"intro:main": "theorem", "intro:three": "corollary"}
CERT_SECTIONS = (4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15)
HEADER = ["number", "type", "label", "aliases"]
KEY = r"([A-Za-z0-9_.:-]+)"
LABEL = re.compile(r"\\label\s*\{" + KEY + r"\}")
REF = re.compile(r"\\(?:auto|eq|page)?ref\*?\s*\{" + KEY + r"\}")
MARKER = re.compile(r"% === (BEGIN|END) (sections/sec(\d{2})[\w.]+) ===")
BLOCK = re.compile(r"\\(begin|end)\s*\{(" + "|".join(SHARED) + r"|proof)\}")


class Result(NamedTuple):
    number: str
    kind: str
    label: str
    aliases: str


def require(ok, message: str) -> None:
    if not ok:
        raise ValueError(message)


def read_source(root: Path) -> tuple[str, dict[int, str]]:
    """Extract the one document and its sixteen marked, numbered sections."""
    pieces: dict[int, list[str]] = {}
    text = []
    section = None
    active = False
    for line in (root / "paper.tex").read_text("utf-8").splitlines():
        marker = MARKER.fullmatch(line.strip())
        if marker:
            action, filename, number = marker.groups()
            require(active, f"Section marker outside document: {filename}")
            if action == "BEGIN":
                require(section is None and int(number) == len(pieces) + 1,
                        f"Nested, duplicated or out-of-order section: {filename}")
                section = filename
                pieces[int(number)] = []
            else:
                require(section == filename, f"Mismatched end marker: {filename}")
                section = None
            continue
        # An odd run of backslashes escapes a percent sign.
        line = re.sub(r"(?<!\\)((?:\\\\)*)%.*", r"\1", line)
        text.append(line)
        if r"\begin{document}" in line:
            active = True
        if r"\end{document}" in line:
            active = False
        if section is not None:
            pieces[len(pieces)].append(line)
        else:
            require(not BLOCK.search(line) and not re.search(r"\\section\s*\{", line),
                    "Numbered environment, proof or section outside marked sections")
    source = "\n".join(text)
    require(source.count(r"\begin{document}") == source.count(r"\end{document}") == 1
            and source.rstrip().endswith(r"\end{document}"), "Invalid document boundaries")
    require(section is None and len(pieces) == 16, "Missing section or end marker")
    require(not re.search(r"\\(?:input|include|endinput|iffalse|appendix)\b", source)
            and r"\begin{addedlemma}" not in source, "Expected one flat, active source")
    preamble, body = source.split(r"\begin{document}")
    for kind in SHARED:
        counter = (r"\newtheorem{theorem}{Theorem}[section]" if kind == "theorem"
                   else rf"\newtheorem{{{kind}}}[theorem]{{{kind.title()}}}")
        require(preamble.count(counter) == 1, f"Unexpected theorem counter for {kind}")
    require(not re.search(r"\\(?:setcounter|addtocounter|refstepcounter|stepcounter)"
                          r"\s*\{(?:section|theorem)\}", source), "Manual counter change")
    sections = {n: "\n".join(lines) for n, lines in pieces.items()}
    for n, section_text in sections.items():
        headers = list(re.finditer(r"\\section\s*\{", section_text))
        first = BLOCK.search(section_text)
        require(len(headers) == 1 and first and headers[0].start() < first.start(),
                f"Expected one numbered section starting block {n}")
    return body, sections


def read_blocks(source: str):
    """Yield complete result, proof and other shared-counter environments."""
    first = None
    for token in BLOCK.finditer(source):
        action, kind = token.groups()
        if action == "begin":
            require(first is None, f"Nested or unclosed environment before {kind}")
            first = token
        else:
            require(first is not None and first[2] == kind, f"Unpaired end of {kind}")
            content = source[first.end():token.start()].strip()
            heading = ""
            if content.startswith("["):
                heading, sep, content = content[1:].partition("]")
                require(sep, f"Unclosed heading in {kind}")
            yield kind, heading, content.strip()
            first = None
    require(first is None, "Unclosed result or proof")


def collect(sections: dict[int, str]):
    rows = []
    statements, proofs = {}, {}
    for n, section in sections.items():
        counter = 0
        pending = None
        for kind, heading, content in read_blocks(section):
            if kind == "proof":
                label = pending
                if heading:
                    match = re.fullmatch(r"Proof of (Theorem|Corollary)[~ ]+\\ref\{" + KEY + r"\}", heading)
                    require(n == 16 and pending is None and match
                            and DEFERRED.get(match[2]) == match[1].lower(),
                            f"Unexpected named proof in section {n}: {heading}")
                    label = match[2]
                require(label in statements and label not in proofs and content,
                        f"Unbound, repeated or empty proof in section {n}: {label}")
                proofs[label] = content
                pending = None
                continue
            require(pending is None, f"Missing proof for {pending}")
            counter += 1
            if kind not in RESULTS:
                continue
            keys = []
            while match := LABEL.match(content):
                keys.append(match[1])
                content = content[match.end():].lstrip()
            require(keys and content, f"Unlabelled or empty {kind} at {n}.{counter}")
            label = keys[0]
            require(label not in statements, f"Duplicate result {label}")
            rows.append(Result(f"{n}.{counter}", kind, label, " ".join(keys[1:])))
            statements[label] = heading + "\n" + content
            if label in DEFERRED:
                require(n == 1 and DEFERRED[label] == kind, f"Invalid declaration of {label}")
            else:
                pending = label
        require(pending is None, f"Missing proof for {pending}")
    require(len(rows) == 180, f"Expected 180 results, found {len(rows)}")
    require(statements.keys() == proofs.keys(), f"Missing proofs: {sorted(statements.keys() - proofs.keys())}")
    require(list(proofs)[-3:] == ["intro:single", "intro:main", "intro:three"],
            "Invalid final proof sequence")
    return rows, statements, proofs


def check_inventory(root: Path, rows: list[Result], aux: Path | None) -> None:
    with (root / "results.csv").open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.reader(stream, strict=True)
        require(next(reader, None) == HEADER, "Unexpected results.csv header")
        for i, result in enumerate(rows, 2):
            stored = next(reader, None)
            require(stored == list(result), f"results.csv row {i}: source gives {result}, CSV gives {stored}")
        require(next(reader, None) is None, "Unexpected trailing CSV rows")
    if aux is None and (root / "paper.aux").exists():
        aux = root / "paper.aux"
    if aux is not None:
        numbers = {}
        for key, value in re.findall(r"\\newlabel\{([^}]+)\}\{\{([^{}]*)\}", aux.read_text("utf-8")):
            require(key not in numbers, f"Duplicate auxiliary label {key}")
            numbers[key] = value
        for row in rows:
            for key in [row.label, *row.aliases.split()]:
                require(numbers.get(key) == row.number, f"{aux.name}: wrong or missing number for {key}")


def dependency_counts(rows, statements, proofs) -> dict[str, int]:
    order = {key: i for i, key in enumerate(proofs)}
    section = {r.label: int(r.number.split(".")[0]) for r in rows}
    names = {key: r.label for r in rows for key in [r.label, *r.aliases.split()]}
    owned = {key: label for block in (statements, proofs)
             for label, text in block.items() for key in LABEL.findall(text)}
    direct, both, broad = set(), set(), set()
    for block in (proofs, statements):
        for label, text in block.items():
            for ref in REF.findall(text):
                if ref in names:
                    edge = (label, names[ref])
                    if block is proofs:
                        direct.add(edge)
                    both.add(edge)
                    broad.add(edge)
                elif ref in owned and owned[ref] != label:
                    broad.add((label, owned[ref]))
    # Strict descent in proof order rules out all cycles, including self-edges.
    for label, prerequisite in sorted(broad):
        require(order[prerequisite] < order[label],
                f"Later or circular prerequisite: {label} -> {prerequisite}")
        part2 = 6 <= section[prerequisite] <= 11
        if part2 and 12 <= section[label] <= 15:
            require(prerequisite in {"neg:unit", "two:width", "two:middle"},
                    f"Unexpected Part II dependency: {label} -> {prerequisite}")
        if label == "neg:unit":
            require(section[prerequisite] in (2, 3) or prerequisite == "two:width",
                    f"Unexpected reference-slope dependency: {prerequisite}")
    require({("intro:main", "intro:single"), ("intro:main", "intro:dist"),
             ("intro:three", "intro:main")} <= direct, "Missing final proof dependency")
    return {"proof_edges": len(direct), "statement_and_proof_edges": len(both),
            "including_owned_label_edges": len(broad)}


def certificate_calls(text: str):
    """Read four balanced, nonempty groups after each literal certificate command."""
    for match in re.finditer(r"\\certref\b", text):
        fields = []
        pos = match.end()
        for title in ("program", "function", "inputs", "checks"):
            while pos < len(text) and text[pos].isspace():
                pos += 1
            require(pos < len(text) and text[pos] == "{",
                    f"Malformed certificate reference: missing {title}")
            pos += 1
            start = pos
            depth = 1
            while pos < len(text) and depth:
                if text[pos] == "\\":
                    pos += 2
                    continue
                depth += int(text[pos] == "{") - int(text[pos] == "}")
                pos += 1
            value = text[start:pos-1].strip()
            require(not depth and value and r"\certref" not in value,
                    f"Malformed certificate reference: invalid {title}")
            fields.append(value)
        yield tuple(fields)


def certificate_links(root: Path, body: str, sections: dict[int, str]) -> dict[str, int]:
    """Resolve callouts to module-level suites referenced from the entry point."""
    files = sorted((root / "certs").glob("cert_*.py"))
    require(len(files) == len(CERT_SECTIONS), "Incomplete certificate suite")
    by_section, suites = {}, {}
    for n, file in zip(CERT_SECTIONS, files):
        require(file.name.startswith(f"cert_{n:02d}_"), f"Wrong certificate for section {n}")
        by_section[n] = file.name
        tree = ast.parse(file.read_text("utf-8"))
        functions = {f.name: f for f in tree.body if isinstance(f, ast.FunctionDef)}
        require(len(functions) == sum(isinstance(f, ast.FunctionDef) for f in tree.body),
                f"Duplicate functions in {file.name}")
        entries = [node for node in tree.body if isinstance(node, ast.If)
                   and ast.unparse(node.test) == "__name__ == '__main__'"]
        require(len(entries) == 1, f"Missing or ambiguous entry point in {file.name}")
        pending = list(entries[0].body)
        seen = set()
        while pending:
            for node in ast.walk(pending.pop()):
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    target = node.func.id
                    if target in functions and target not in seen:
                        seen.add(target)
                        pending.append(functions[target])
        suites[file.name] = {s for s in functions if s.startswith(("verify_", "check_"))}
        require(suites[file.name] and suites[file.name] <= seen, f"Unreachable suite in {file.name}")
    pairs = []
    for n, section in sections.items():
        for file, names, inputs, checks in certificate_calls(section):
            require(file == by_section.get(n),
                    f"Unresolved certificate reference for section {n}: {file}")
            pairs.append((file, names))
    require(len(pairs) == len(re.findall(r"\\certref\b", body)), "Malformed certificate reference")
    called = set()
    for file, names in pairs:
        for item in names.split(","):
            name = item.strip().removesuffix("()")
            require(name in suites.get(file, set()), f"Unresolved certificate reference {file} / {name}")
            called.add((file, name))
    for n, section in sections.items():
        for name in re.findall(r"\\cert\s*\{([^{}]+)\}", section):
            if name.startswith(("check_", "verify_")):
                file = by_section.get(n)
                require(name in suites.get(file, set()), f"Unresolved suite in section {n}: {name}")
                called.add((file, name))
            elif name.removeprefix("certs/").startswith("cert_"):
                require(name.removeprefix("certs/") in suites, f"Unresolved certificate file: {name}")
    expected = {(file, name) for file, names in suites.items() for name in names}
    require(called == expected, f"Unreferenced certificate functions: {sorted(expected - called)}")
    return {"certrefs": len(pairs), "certificate_functions": len(called), "certificates": len(files)}


def inspect(root: Path = ROOT, aux: Path | None = None) -> tuple[dict, set[str]]:
    body, sections = read_source(root)
    labels, refs = LABEL.findall(body), REF.findall(body)
    require(len(labels) == len(set(labels)), "Duplicate TeX label")
    require(len(labels) == len(re.findall(r"\\label\b", body)), "Malformed TeX label")
    require(len(refs) == len(re.findall(r"\\(?:auto|eq|page)?ref\b", body)), "Malformed TeX reference")
    require(set(refs) <= set(labels), f"Undefined references: {sorted(set(refs) - set(labels))}")
    bib = re.findall(r"\\bibitem(?:\[[^\]]*\])?\s*\{" + KEY + r"\}", body)
    cites = re.findall(r"\\cite(?:\[[^\]]*\])?\s*\{([^{}]+)\}", body)
    cited = {key.strip() for group in cites for key in group.split(",")}
    require(len(bib) == len(re.findall(r"\\bibitem\b", body)) == len(set(bib)), "Invalid bibliography keys")
    require(len(cites) == len(re.findall(r"\\cite\b", body)), "Malformed citation")
    require(set(bib) == cited, f"Missing or uncited bibliography entries: {sorted(set(bib) ^ cited)}")
    rows, statements, proofs = collect(sections)
    check_inventory(root, rows, aux)
    summary = {
        "results": len(rows), "proofs": len(proofs), "sections": len(sections),
        "unique_labels": len(labels), "cross_references": len(refs), "citations": len(bib),
        **dependency_counts(rows, statements, proofs), **certificate_links(root, body, sections),
    }
    return summary, set(labels)


def validate(verbose: bool = True, aux: Path | None = None) -> dict:
    summary, _ = inspect(ROOT, aux)
    if verbose:
        print("Proof index", json.dumps(summary, sort_keys=True))
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--aux", type=Path, help="Also compare numbers with this LaTeX auxiliary file")
    validate(aux=parser.parse_args().aux)

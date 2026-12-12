"""Negative tests for the shipped Python checks. Run python -I -B test_verify.py.

Each test uses a temporary copy. No Lean build or live certificates are needed.
"""
from __future__ import annotations

import copy
import csv
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent
VERIFY = runpy.run_path(str(ROOT / "verify.py"))
INDEX = runpy.run_path(str(ROOT / "proof_index.py"))


class VerificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = VERIFY["source_hashes"](ROOT)
        cls.summary, cls.labels = INDEX["inspect"](ROOT)
        cls.record = json.loads((ROOT / "record.json").read_text("utf-8"))
        cls.domains = json.loads((ROOT / "domains.json").read_text("utf-8"))

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "certs").mkdir()
        for name in [*self.sources, "record.json", "domains.json"]:
            shutil.copyfile(ROOT / name, self.root / name)
        self.paper = self.root / "paper.tex"

    def run_driver(self, *args):
        return subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", "verify.py", *args],
                              cwd=self.root, capture_output=True, encoding="utf-8", check=False)

    def test_valid_source_and_portable_line_endings(self):
        for name in self.sources:
            path = self.root / name
            path.write_bytes(path.read_bytes().replace(b"\r\n", b"\n").replace(b"\n", b"\r\n"))
        proc = self.run_driver("--index-only")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("No certificates executed", proc.stdout)

    def test_either_missing_record_fails(self):
        for name in ("record.json", "domains.json"):
            with self.subTest(name=name):
                (self.root / name).unlink()
                proc = self.run_driver("--index-only")
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn(name, proc.stderr)
                shutil.copyfile(ROOT / name, self.root / name)

    def test_selecting_one_module_checks_all_sources(self):
        other = self.root / "certs/cert_04_cubic.py"
        other.write_bytes(other.read_bytes() + b"\n")
        proc = self.run_driver("--only", "cert_08_posdef_middle.py")
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("source filenames or SHA-256", proc.stderr)
        self.assertNotIn("[1/1]", proc.stdout)

    def test_scoped_certificate_callouts(self):
        text = r"\certref{suite.py}{check_one, check_two}{A set $\{x_{ij}\}$.}{The sign of $x_{11}$.}"
        calls = INDEX["certificate_calls"]
        self.assertEqual(list(calls(text))[0][-1], "The sign of $x_{11}$.")
        for bad in (text[:-1], text.split("{A set")[0] + "{}{OK}",
                    text.split("{A set")[0] + "{input}{}", text.split("{A set")[0]):
            with self.assertRaisesRegex(ValueError, "Malformed certificate"):
                list(calls(bad))

    def test_manifest_corruption(self):
        name = "cert_08_posdef_middle.py"
        for key in ("summary", "total_domains", "domains_sha256", "sources", "certificates",
                    "one_hash", "missing_module", "domain_count", "sha256", "output", "changed_row"):
            with self.subTest(key=key):
                record = copy.deepcopy(self.record)
                domains = copy.deepcopy(self.domains)
                if key in record:
                    del record[key]
                elif key == "one_hash":
                    record["sources"]["certs/_kernel.py"] = "0" * 64
                elif key == "missing_module":
                    del domains[name]
                elif key == "changed_row":
                    domains[name][0]["test"] += "!"
                else:
                    record["certificates"][name][key] = 0 if key == "domain_count" else "other"
                with self.assertRaises(ValueError):
                    VERIFY["check_record"](record, domains, self.summary, self.sources,
                                           sorted(self.domains), self.labels)

    def test_duplicate_json_keys(self):
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            VERIFY["read_object"]('{"name":"first","name":"second"}')

    def test_final_section_and_proofs(self):
        # Test the parser directly so the hash check cannot mask a missed dependency.
        text = self.paper.read_text("utf-8")
        header = r"\begin{proof}[Proof of Theorem~\ref{intro:main}]"
        start = text.index(header)
        end = text.index(r"\end{proof}", start) + len(r"\end{proof}")
        cases = {
            "omitted section": text[:text.index("% === BEGIN sections/sec16")] + r"\end{document}",
            "missing proof": text[:start] + text[end:],
            "repeated proof": text[:end] + text[start:],
            "empty proof": text[:start] + header + r"\end{proof}" + text[end:],
            "cycle": text.replace(header, header + r"\ref{intro:three}"),
            "undefined": text.replace(header, header + r"\ref{missing:result}"),
            "wrong owner": text.replace(header, r"\begin{proof}[Proof of Theorem~\ref{geom:disk}]"),
            "alias forward reference": text.replace(r"\begin{proof}", r"\begin{proof}\ref{cub:ray}", 1),
        }
        for name, modified in cases.items():
            with self.subTest(name=name):
                self.paper.write_text(modified, "utf-8")
                with self.assertRaises(ValueError):
                    INDEX["inspect"](self.root)

    def test_inventory_order_and_numbering(self):
        rows = INDEX["collect"](INDEX["read_source"](self.root)[1])[0]
        for column in ("order", "kind", "number", "label", "aliases"):
            with self.subTest(column=column):
                altered = list(rows)
                if column == "order":
                    altered[0], altered[1] = rows[1], rows[0]
                else:
                    altered[0] = rows[0]._replace(**{column: "other"})
                with (self.root / "results.csv").open("w", encoding="utf-8", newline="") as stream:
                    writer = csv.writer(stream)
                    writer.writerow(INDEX["HEADER"])
                    writer.writerows(altered)
                with self.assertRaisesRegex(ValueError, "results.csv"):
                    INDEX["check_inventory"](self.root, rows, None)

    def test_auxiliary_numbers(self):
        rows = INDEX["collect"](INDEX["read_source"](self.root)[1])[0]
        aux = self.root / "paper.aux"
        aux.write_text(r"\newlabel{intro:main}{{9.9}{1}}", "utf-8")
        with self.assertRaisesRegex(ValueError, "intro:main"):
            INDEX["check_inventory"](self.root, rows, None)

    def test_unbound_certificate_callout(self):
        text = self.paper.read_text("utf-8")
        old = "check_moving_section_and_series"
        self.assertIn(old, text)
        self.paper.write_text(text.replace(old, "check_unknown"), "utf-8")
        with self.assertRaisesRegex(ValueError, "Unresolved"):
            INDEX["inspect"](self.root)

    def test_uncalled_suite(self):
        source = self.root / "certs/cert_04_cubic.py"
        text = source.read_text("utf-8")
        call = "\n    check_moving_section_and_series()\n"
        self.assertEqual(text.count(call), 1)
        source.write_text(text.replace(call, "\n"), "utf-8")
        with self.assertRaisesRegex(ValueError, "Unreachable"):
            INDEX["inspect"](self.root)

    def test_unbound_domain_reference(self):
        rows = [{"test": "intentional error", "ref": "missing:result"}]
        with self.assertRaisesRegex(ValueError, "Unknown DOMAIN reference"):
            VERIFY["check_domains"]("example", rows, self.labels)

    def test_inexact_literals_and_false_guard(self):
        source = self.root / "certs/_kernel.py"
        source.write_text(source.read_text("utf-8") + "\nvalue = 0.1\n", "utf-8")
        with self.assertRaisesRegex(ValueError, "Inexact"):
            VERIFY["static_audit"](source)
        source.write_text("# if not __debug__: raise RuntimeError()\n", "utf-8")
        with self.assertRaisesRegex(ValueError, "guard"):
            VERIFY["static_audit"](source)


if __name__ == "__main__":
    unittest.main()

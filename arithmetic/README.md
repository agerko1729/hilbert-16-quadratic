# Arithmetic checks for *Four Limit Cycles for Planar Quadratic Vector Fields*

Eleven Python programs check specific identities and inequalities in
Sections 4–15. At each calculation the manuscript lists what is **Given**
and what the program **Checked**. The argument that an orbit satisfies the
hypotheses belongs to the printed proof. The [Lean proof](../Solution.lean)
is independent of these programs.

## Run a calculation without the manuscript

Use Python 3.12 in a virtual environment. From this directory, install the
pinned dependencies and run, for example, the checks for Section 8.

```sh
python -m pip install -r requirements.txt
python certs/cert_08_posdef_middle.py --domains
```

Each [program](certs/) is named for its section. To run all eleven in a
POSIX shell, use

```sh
for script in certs/cert_*.py; do python "$script" || exit 1; done
```

After installation the checks run offline. Leave assertions enabled.
The [recorded output](certificate-output.txt) includes the rows printed
with `--domains`.

## Check the calculations against the manuscript

The [published PDF](../paper.pdf) is at the repository root. Its
[LaTeX source](paper.tex) is here alongside [`verify.py`](verify.py),
so no separate download is needed. The verifier replaces CRLF line endings
with LF before hashing. The expected SHA-256 of `paper.tex` is

```text
c082cae744405314f271c184504d1c93f8321ca9c59e9c6cf3ed3c3cd6b47fd3
```

From this directory run

```sh
python -m unittest -q test_verify
python verify.py
```

The verifier checks the [result index](results.csv) and the source hashes
in [record.json](record.json). It reruns all eleven programs, compares their
output and [292 recorded rows](domains.json), and checks that each program
refuses to run with assertions disabled. To compare result numbers with a
compiled copy of the article, use `python verify.py --aux paper.aux`
after typesetting the same source. The option `--index-only` skips the
live calculations. Avoid `--write-record` when reproducing this version
because it replaces the reference data.

The [0BSD license](../LICENSE) covers the software. The manuscript in PDF
and LaTeX is outside the scope of that license. Sections 1.4 and 16.3
describe the checks.

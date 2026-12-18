# 261 phase portraits

[Open the standalone PDF](../portraits.pdf) · [Download it](../portraits.pdf?raw=true) · [Page index](index.tsv)

[![Portrait 259 with a triple nest and a single companion cycle](preview.png)](../portraits.pdf)

The atlas has one vector drawing per page and no front matter. Use the
PDF bookmarks or the index to find a row. The 261 distinct keys are those
of the manuscript. A key can distinguish chambers that have similar
orbit counts and drawings. The pictures alone do not establish separation
or completeness.

| Pages | Number of periodic orbits | Nest sizes |
|---|---:|---|
| 1–39 | 0 | none |
| 40–123 | 1 | 1 |
| 124–203 | 2 | 2 |
| 204–221 | 2 | 1 + 1 |
| 222–245 | 3 | 3 |
| 246–253 | 3 | 2 + 1 |
| 254–261 | 4 | 3 + 1 |

## Reading a portrait

Blue curves follow the numerical flow. Arrowheads point forward in time.
The outer circle represents infinity, with both ends of every projective
direction shown. The finite plane occupies the open disk. The origin,
aspect ratio and radial scale of the display can vary from page to page.

On pages 1–39 the disk shows the integer field printed beside it. On the
other pages, the manuscript supplies a second family of representatives
for each key. At parameter zero this family has a weak focus at A.
For sufficiently small positive parameter it has the indicated cycles.
Some shrink to points as the parameter decreases to zero.

* The disk shows the flow **at the weak limit**. Equilibrium symbols give
  the types **after unfolding**, at their limiting locations. This lets
  the two scales be read together. The limiting field is itself on the
  discriminant.
* The nest diagrams distinguish the two possible foci A and B. They show
  rotation, stability and nesting schematically. Semiaxes and distances
  cannot be read off these circles.
* On pages 246–261, the cycle at B persists at the limit. Its numerical
  trace is also drawn on the disk. The radial compression on these pages
  keeps that large finite orbit visibly separate from infinity.

The field named in the bottom right is the primitive integer representative
with the same key. On the occupied pages it can have different coefficients
and geometry from the family used for the drawing. The exact tables
`chamber-keys.tsv`, `integer-fields.tsv`, `weak-limits.tsv` and
`unfoldings.tsv` are in the manuscript's [source package](../source.zip).
The plots illustrate the catalogue. They do not certify trajectories or
identify every separatrix connection.

## Reproduce

Extract `source.zip` into a directory outside the checkout. From this
directory of scripts, run the following, replacing `/path/to/anc` with
the extracted ancillary directory. The scripts use Python 3, NumPy,
ReportLab, pypdf and Node.js.

```sh
python -B scenes.py /path/to/anc out
python frames.py out
node flow.js out
python draw.py out portraits.pdf
python verify.py out portraits.pdf
```

The first script checks each key with the rational and interval calculations
in `alternativekeys.py`. The second chooses an orientation-preserving
affine chart. The flow calculation takes Runge–Kutta steps along the
normalized field. For the 16 finite companion curves it checks convergence
of the ray returns and compares two step sizes. The last script checks
the index, every PDF page, the bookmarks, and the winding numbers of
these curves about all the finite equilibria. Numerical convergence is
not a rigorous error bound.

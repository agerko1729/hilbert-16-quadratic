# The cycle discriminant of planar quadratic vector fields

**There are exactly 261 connected components in the complement of the cycle discriminant.**
[Exact261.lean](lean/Exact261.lean) proves the equality with no hypotheses.
[ChambersByCount261.lean](lean/ChambersByCount261.lean) gives the distribution.

| Periodic orbits | 0 | 1 | 2 | 3 | 4 | Total |
|---|---:|---:|---:|---:|---:|---:|
| Components | 39 | 84 | 98 | 32 | 8 | **261** |

## Downloads

* [Manuscript (PDF, 545 pages)](paper.pdf) · [LaTeX and ancillary files (ZIP)](source.zip) · [Submission metadata](metadata.txt)
* [Lean source and build instructions](lean/README.md) · [Lean package (ZIP)](lean.zip) · [Kernel verification record](lean/checked.txt)
* [261 phase portraits (PDF)](portraits.pdf) · [Page index](atlas/index.tsv) · [Drawing conventions and source](atlas/)

## Scope

Vary all twelve coefficients of the two polynomials of degree at most
two. On the closed northern hemisphere of the Poincaré sphere, exclude
fields with a nonhyperbolic equilibrium, a periodic orbit of transverse
multiplier one, or a nonempty closed directed chain of saddle connections.
Take the closure of their union in coefficient space. This is the
[cycle discriminant](lean/Problem261.lean).

No coordinate or time symmetries are factored out of the final count.
Open saddle connections can change within a component. The theorem
gives no count of isotopy classes of complete phase portraits.

## Verification

The [fresh kernel replay](lean/checked.txt) checks the total, the
distribution, and [existence of 261 integer representatives](lean/IntegralCoverage261.lean)
such that every field in the complement is joined by a path to exactly
one representative. The axiom dependencies of all local declarations
are contained in `propext`, `Classical.choice` and `Quot.sound`.

The proof of the count is independent of the numerical cube radius
and of the particular integer list in the paper. These have separate
arguments and checks in the manuscript. The atlas is illustrative.
For the 222 occupied chambers, the disk shows the flow of a limiting
field and the insets show the cycles after perturbation schematically.

The paper and its ancillary checks build separately from the Lean
chamber project. To rebuild the paper, extract `source.zip` into a
new directory and run pdfLaTeX on `main.tex` until references stabilize.
See `anc/README.txt` for the exact field tables and the earlier return
comparisons. The [separate replay for §17](return-comparisons.txt)
prints 2,596 declarations and expands 1,115 premises. Its digest matches
the 158 Lean modules, name lists and checker in the manuscript archive.
Appendix A connects the manuscript and the Lean chamber proof.

To replay the Lean chamber proof, follow the
[build instructions](lean/README.md#reproduction) using a clean
checkout of the [pinned parent revision](https://github.com/agerko1729/hilbert-16-quadratic/tree/6d37592575d94f88fe62dfdfc4c5bff25506a7fd).
The original Lake targets and theorem statements are unchanged.

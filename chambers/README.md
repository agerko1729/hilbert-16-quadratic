# The cycle discriminant of planar quadratic vector fields

[Read the manuscript (PDF, 540 pages)](paper.pdf) · [Download the LaTeX source and ancillary files](source.zip) · [Lean source and verification instructions](lean/)

[261 portraits (PDF)](portraits.pdf) · [Page index](atlas/index.tsv) · [How to read and reproduce the drawings](atlas/)

For each real planar vector field of degree at most two, consider its Poincaré
compactification. Exclude nonhyperbolic equilibria, neutral periodic orbits,
and **closed directed** chains of saddle connections. Take the closure of this
union in the full space of twelve coefficients. The manuscript counts the
connected components of the complement. An individual saddle connection
need not exclude a field.

## Manuscript claim

| Periodic orbits | 0 | 1 | 2 | 3 | 4 | Total |
|---|---:|---:|---:|---:|---:|---:|
| Components | 39 | 84 | 98 | 32 | 8 | 261 |

This is a chamber count for the cycle discriminant. Finer distinctions among
separatrices can persist within a chamber.

## Formal proof status on 18 December 2026

The upper bound of 261 is **open in Lean**. The [lower-bound theorem](lean/Sum261261.lean)
has no hypotheses. The [unconditional reduction](lean/ExactOneBound261.lean)
proves **B₂ = 125 + 4N**, where N counts normalized chambers with
three directions at infinity and cycles around a single equilibrium.

| Family | Full chamber count in Lean |
|---|---:|
| [No cycles](lean/EmptyExact261.lean) | 39 |
| [One occupied nest and one direction at infinity](lean/ExactOneBound261.lean) | 52 |
| [Two occupied nests](lean/ExactTwoBounds261.lean) | 34 |
| One occupied nest and three directions at infinity | 4N ≥ 136 |

The sole remaining family needs **N ≤ 34**. The [layer reduction](lean/LastRows261.lean)
makes this equivalent to at most 14, 14 and 6 normalized chambers
with one, two and three cycles respectively. Lean proves the matching
lower bounds. [The gap theorem](lean/LastGap261.lean) shows that if the
total exceeds 261, it is at least 265.

The [middle return theorem](lean/TridentTight261.lean) handles both signs
of the chart parameter in a limiting triple nest. A [saddle slope estimate](lean/CrestTube261.lean) and a
[conditional outer return test](lean/LagBarrier261.lean) address the
outer orbit. Verification of the test hypotheses and the remaining
chamber coverage are still in progress.

[Problem261.lean](lean/Problem261.lean) defines the coefficient space,
events and target. `Chambers.ExactCount` names the proposition awaiting proof.

The [build and audit record](lean/README.md) gives the status of this source
snapshot. The proof of the limit-cycle bound in the parent project is a
dependency. The Palomar record for that project does not verify this count.
The separate Lean comparisons in the manuscript's ancillary files address
individual return maps.

## Files and reproducibility

`source.zip` is the manuscript's submission package. Extract it to a new
directory and compile `main.tex` with pdfLaTeX until the references stabilize.
The directory `anc/` includes the exact field tables and the paper's auxiliary
checks. See `anc/chamber-keys.tsv` for the correspondence between the
primitive integer examples and the weak-focus families.

The chamber proofs in `lean/` build separately against
[the pinned parent revision](https://github.com/agerko1729/hilbert-16-quadratic/tree/6d37592575d94f88fe62dfdfc4c5bff25506a7fd).
They leave the original Lake targets and theorem statements unchanged.

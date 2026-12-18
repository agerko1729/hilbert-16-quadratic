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
has no hypotheses. The exact counts include
[39 chambers without cycles](lean/EmptyExact261.lean),
[18 with two occupied nests and one direction at infinity](lean/CrowdNine261.lean),
and [8 with four cycles](lean/AscendFour261.lean). The last two categories
overlap. For one direction at infinity, there are also exactly
[24 chambers with two cycles in a single nest](lean/CrowdNormalizedSix261.lean).
One cycle with two finite saddles, a source and a sink gives
[one normalized chamber](lean/RichRow261.lean) when the source is marked
and rotation is fixed. Space and time reversal give four in that family.

For three directions at infinity, one finite saddle, one source and
two nested cycles, there are [exactly two normalized components](lean/StrandPairEnd261.lean).
With a single cycle in that family there is [exactly one](lean/ReedSingleEnd261.lean).
For three directions with three cycles occupying two nests, Lean also
proves [coverage for both marked nest sizes](lean/AscendDuets261.lean).
For one direction, [one access question](lean/SectorOneRest261.lean)
remains in the single-nest count of 13.

The [remaining three upper bounds](lean/ExactThreeBounds261.lean)
are equivalent jointly to the target equality. [Problem261.lean](lean/Problem261.lean)
defines the coefficient space, the events and the target. Defining
`Chambers.ExactCount` as a proposition does not prove it.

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

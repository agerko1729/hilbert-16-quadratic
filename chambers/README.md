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

## Formal proof status on 19 December 2026

The upper bound of 261 is **open in Lean**. The [lower-bound theorem](lean/Sum261261.lean)
has no hypotheses. The [unconditional reduction](lean/CrestThree261.lean)
proves **B₂ = 149 + 4(N₁ + N₂)**. Nᵢ counts normalized chambers
with three directions at infinity and i cycles around a single equilibrium.

| Family | Full chamber count in Lean |
|---|---:|
| [No cycles](lean/EmptyExact261.lean) | 39 |
| [One occupied nest and one direction at infinity](lean/ExactOneBound261.lean) | 52 |
| [Two occupied nests](lean/ExactTwoBounds261.lean) | 34 |
| [Three cycles in one nest and three directions](lean/CrestThree261.lean) | 24 |
| One cycle and three directions | 4N₁ ≥ 56 |
| Two cycles in one nest and three directions | 4N₂ ≥ 56 |

Lean proves equality is equivalent to **N₁ ≤ 14 and N₂ ≤ 14**.
[Four estimates organized by finite equilibria](lean/CrestFour261.lean)
would suffice. For two finite saddles and two finite nonsaddles, Lean now
proves at most [six normalized chambers with one cycle](lean/WakeEnd261.lean)
and [four with two nested cycles](lean/InletEnd261.lean). [The gap theorem](lean/LastGap261.lean) shows that if the
total exceeds 261, it is at least 265.

The [triple-nest covering proof](lean/CrestThree261.lean) now includes
the outer orbit. It uses a [deformed boundary](lean/CrestMotion261.lean)
to force the required displacement even when the old orbits approach a saddle.

For a sink with two cycles and three finite saddles in the opposite-root
family, the [new access theorem](lean/JettyDoubleAccess261.lean)
takes both cycles to an attracting weak focus of order two.
It uses [the saddle and neutral return comparisons](lean/JettyChoice261.lean)
in the manuscript. The [connectivity theorem](lean/DeltaBay261.lean)
joins any two such fields by a path in U. It uses a
[uniform estimate on saddle loops](lean/DeltaTube261.lean)
that also covers the simultaneous limit A, C → ∞. For the other families,
Lean joins the small-cycle chambers along [three convex regions](lean/ReefDomain261.lean)
and [across a shared boundary](lean/ReefBridge261.lean).
[The sink access theorem](lean/SurgeBasin261.lean) covers the
positive-root sinks as well. [The source reduction](lean/SpringAccess261.lean)
takes all three source cases to a field with a finite saddle of
positive trace and a strict angular inequality. The [bypass theorem](lean/HingeMarch261.lean) connects regular
fields even across certain exceptional parameters. The
[terminal interval theorem](lean/HingeRoute261.lean) controls the
pair of sign changes along strictly turning paths. The [weak-focus reduction](lean/HingeOreDim261.lean)
covers all nonpositive first coefficients.

The [three-saddle proof](lean/HingePierEnd261.lean) covers all two-cycle
fields with one nonsaddle and three finite saddles. A missed class
would give a weak pair in the opposite-root family. A limiting field
minimizing the parameter A still has a periodic orbit. At a neutral
orbit the [strict return comparison](lean/HingePierKite261.lean)
gives an inward return at a smaller A. A
[second comparison](lean/HingeGustStamp261.lean) puts this field in the
closure of the missed classes, contradicting minimality. The
[one-saddle proof](lean/SkiesPoplarDoubles261.lean) covers pairs with
three nonsaddles and one finite saddle. Both sectors have at most
three normalized chambers each.

With two finite nonsaddles, a [shear of the field](lean/ZephyrFolds261.lean)
reduces the one-cycle sink case to a weak focus or a neutral orbit.
Lean covers [attracting ordinary weak foci](lean/ZephyrGlenHome261.lean)
and a [range of repelling and higher-order foci](lean/ZephyrLakeEnd261.lean).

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

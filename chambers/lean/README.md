# Cycle chambers of planar quadratic fields

## Result

This source package establishes **at least 261 connected components**. It leaves
the equality open in Lean. The conclusion of `Chambers.lower261` is
`261 ≤ Chambers.B2`, with no hypotheses. The type of `Chambers.ExactCount`
is `Prop`. Its definition records the desired equality. The declaration
`Chambers.exact_iff_three` reduces that equality to three explicit coverage
bounds on real parameter sets.

## What is counted

`Field261.lean` takes the twelve real coefficients in the order
`1, x, y, x², xy, y²` for each of the two coordinates, with the ordinary
product topology. `Problem261.lean` defines the Poincaré compactification on
the closed northern hemisphere. The events excluded are nonhyperbolic finite
or boundary equilibria, a nonconstant simple periodic orbit with transverse
multiplier one, and a nonempty **directed closed** circuit of saddle
connections. This includes a saddle returning to itself. An open chain alone
does not trigger the circuit condition. The complement `U` is taken after
closing the union of events in coefficient space. `B2` is the cardinality
of `ConnectedComponents U`. It is defined before the classification, and
can take an infinite cardinal value. The result concerns this particular
discriminant. It does not classify isotopy types for the larger discriminant
that excludes every saddle connection.

## Lower bound and reduction

In `Expansion261.lean` the unconditional identity `Affine.normalized_count`
splits the count as follows.

| Parameter set | Checked count or lower bound | Weight |
|---|---:|---:|
| No periodic orbit | 39 | 1 |
| One occupied nest, one angular direction | ≥ 13 | 4 |
| One occupied nest, three angular directions | ≥ 34 | 4 |
| Two occupied nests, one angular direction | 9 | 2 |
| Two occupied nests, three angular directions | ≥ 8 | 2 |

A nest consists of the cycles enclosing a given equilibrium. The marked
normalization selects the origin, trace one and one rotation sign. The
weights account for the number of ways to mark an occupied field and the
symmetries of space and time. For three directions the count identifies
components related by a cyclic change of the named direction. The proof
takes that quotient on components and requires no assumption of a free
action. The five lower bounds give `39 + 4(13 + 34) + 2(9 + 8) = 261`.

`ExactIff261.lean` proves the equivalence even if a parameter set were
to have infinitely many components. `EmptyExact261.lean` proves that exactly 39 chambers contain no orbit.
The theorem `Dual.exact_nine` in `CrowdNine261.lean` gives exactly nine
normalized components with two occupied nests and one direction at infinity.
Their weight of two gives 18 components in the full space.

In `ExactThreeBounds261.lean` the theorem `Chambers.exact_iff_three`
proves that `B2 = 261` is equivalent to the three matching upper bounds
13, 34 and 8 on the five-dimensional families. Each one is still open.
Local constancy of cycle counts alone would not establish coverage.

## Further coverage of the occupied families

* `AscendFour261.lean` and its imports give exactly one normalized
  component for each of 3+1 and 1+3, for either number of directions.
  With weight two these account for all eight four-cycle components.
  `AscendOther261.lean` excludes 3+0 with one direction.
* `BinestExact261.lean` counts 2 and 1 normalized components with two
  occupied nests and leading degree zero. Their weighted total is 6.
* `SecRow261.lean` and `SecTwoRow261.lean` cover one direction and
  one finite saddle with one other equilibrium. They give one normalized
  component with one cycle and two with a pair of nested cycles.
* `OvalOne261.lean` and `VaultRow261.lean` give uniqueness for one
  occupied nest with one or two cycles, one direction and two
  positive-index equilibria.
* `CrowdNormalizedSix261.lean` proves `Pairs.One.exact_six`. With
  one direction at infinity and two cycles in a single nest, there
  are exactly six normalized components, or 24 after the symmetry
  factor. The following eight are included in that count.
* `BendRow261.lean` proves `Flank.row_two_exact`. With one direction,
  two finite saddles and both cycles in one nest, there are exactly two
  normalized components, hence eight in the full space. This subcount
  concerns fields with two cycles. `BendTest261.lean` checks a quartic
  sign condition for preserving the equilibria under radial deformation.
  `BendReach261.lean` and `BendSame261.lean` provide the paths needed
  for coverage.
* `RichRow261.lean` proves `Twin.Branch.Mixed.exact_one`. Fields
  with one direction, two finite saddles, a source, a sink and
  a single cycle around the marked source give one normalized component.
  Time and space symmetries give four full components in the corresponding
  mixed family. `SingleReduce261.lean` reduces the covering problem to
  a family of weak foci. `RichPass261.lean` proves that a path through
  these foci reaches an invariant line in finite parameter time.
  `RichNetwork261.lean` excludes circuits at the endpoint using a
  monotone function on each side of the line. `RichHome261.lean` and
  `RichCovered261.lean` connect the path to a fixed representative.
  The connection for two sources with a surviving exterior cycle
  remains open.
* `StressExterior261.lean` proves uniqueness with one direction,
  one saddle, two sources, one sink and one periodic orbit.
  `SectorOneRest261.lean` proves `OneOrbit.Plus.of_survivors`.
  It reduces the entire bound of 13 to one access question. When
  the exterior cycle survives at a weak focus in the two-source,
  two-saddle family, does its chamber meet one of the two known
  branches? The precise hypothesis is `OneOrbit.Plus.Closes`.
  `HoldPrime261.lean` gives a strict normal form for this case.
  `HoldStart261.lean` connects the original chamber to that
  family. `HoldReach261.lean` transports the chamber through a
  short displacement even at a limit of reachable parameters.
  `HoldBest261.lean` and `HoldGate261.lean` reduce the possible
  endpoints to vanishing of the first focus coefficient or a double
  angular root. The invariant-line endpoint is excluded.
* `ReedSingleEnd261.lean` proves `Sct.singles_count`. For three
  directions, a single finite saddle and a single source, there is
  just one normalized chamber with one cycle.
* `AscendDuets261.lean` proves `Ascend.Duets.three_dual_upper`.
  For three directions and three cycles in two nests, there is at
  most one normalized chamber for each marked nest size. The lower
  bounds in `Dual.eight_minus` come from representatives with both
  sizes. The 1+1 case still requires a covering argument.
* `SkiesBoth261.lean` and `SkiesEastern261.lean` develop the
  three-direction case of leading degree two with four equilibria.
  See `Skies.Pop.reached` and `Skies.East.mixed` for the precise
  hypotheses on the occupied nests.
* `StrandPairEnd261.lean` proves `Sct.doubles_count`. For three
  directions, one finite saddle, one source and two cycles around
  that source, exactly two normalized components occur. The proof
  connects each of the two labels to the order-two focus family.
  It includes simultaneous saddle and finite-equilibrium collisions.
* `AscendBasinLand261.lean` proves `Ascend.Basin.indefinite_weak`.
  In the chart where the parameters `q` and `C` are positive, a
  chamber with three cycles around the mark and the other nest empty
  reaches the trace-zero surface. Other charts remain open.
* `DuplexStamp261.lean` counts 18 full components attached to the
  simultaneous simple Hopf families. This count uses an access condition.

## Guide to the proof

* `Physical261.lean` identifies the variational condition with a unit
  derivative of the physical return. `ClosedEvents261.lean` and
  `NoEscape261.lean` prove closedness of the event locus and local
  persistence. `SimpleLimit261.lean` also treats limits with weak foci.
* `Expansion261.lean` proves the counting identity. `Sum249261.lean`
  combines the single-nest counts. `Sum261261.lean` uses the two-nest
  representatives and their separating labels to finish the lower bound.
* `TieUnequal261.lean` handles a possible tie in the labels for two
  cycles. `OppConcrete261.lean` gives three rational weak-focus fields.
  `OppOrder261.lean`, `OppOrbit261.lean` and `OuterFull261.lean`
  verify their orders and the opposite-side orbit. `OuterSplit261.lean`
  proves the global orbit count after unfolding.
* `Audit261.lean` prints the definitions and theorem statements and
  checks the axiom dependencies of every imported local declaration.

## Reproduction

Use a clean Linux checkout of
[agerko1729/hilbert-16-quadratic](https://github.com/agerko1729/hilbert-16-quadratic/tree/6d37592575d94f88fe62dfdfc4c5bff25506a7fd)
with Lean 4.35.0, Lake and Python 3.10 or later. The upstream manifest pins
mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep the extracted
package separate from the checkout. Run the following in a new directory,
adjusting the path to the script.

```sh
git clone https://github.com/agerko1729/hilbert-16-quadratic.git
cd hilbert-16-quadratic
git checkout --detach 6d37592575d94f88fe62dfdfc4c5bff25506a7fd
lake exe cache get
lake build
lake env python3 /absolute/path/to/replay.py --fresh -j 2 --report run.txt
```

The script checks the upstream sources and manifest, builds all local
modules in a new temporary directory, checks the axiom inventory, and
runs `leanchecker --fresh Audit261`. It requires enough free space for
the upstream build and enough RAM to replay the dependency closure.
Use a new report filename for each run. The final `run.txt` is written
only after successful replay. `run.compiled.txt` is an earlier checkpoint.
The script accepts only `propext`, `Classical.choice` and `Quot.sound`
as dependencies of local declarations. The upstream license is included
in `UPSTREAM-LICENSE`.

## Verification record

The audit checked 40,131 local declarations, including 29,725 theorems.
The 2,308 source modules include the audit. The last build compiled 180
modules and reused 2,128 artifacts whose source, dependency and object
hashes matched receipts from previous isolated builds. The independent
`leanchecker --fresh Audit261` run replayed the full dependency closure.
The [report](checked.txt) includes the statements and axiom dependencies
of the main theorems. The SHA-256 digest of the replay inputs is

```
e8f04ad01206a3fe2cfb79c2ccc927d75407252fc213877c1a2bd42260e772c7
```

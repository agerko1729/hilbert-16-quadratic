# Cycle chambers of planar quadratic fields

## Result

This source package establishes **at least 261 connected components**. It leaves
the equality open in Lean. The conclusion of `Chambers.lower261` is
`261 ≤ Chambers.B2`, with no hypotheses. The type of `Chambers.ExactCount`
is `Prop`. Its definition records the desired equality. The declaration
`Chambers.exact_iff_one` reduces that equality to a single remaining
upper bound for the family with three directions at infinity and one
occupied nest.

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
| One occupied nest, one angular direction | 13 | 4 |
| One occupied nest, three angular directions | ≥ 34 | 4 |
| Two occupied nests, one angular direction | 9 | 2 |
| Two occupied nests, three angular directions | 8 | 2 |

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

The second two-nest count is eight, proved in `AscendEachEight261.lean`.
The unconditional theorem `Chambers.two_nests_exact` counts 34 full
chambers with two occupied nests. The one-nest family with one
direction has exactly 13 normalized chambers, hence 52 full chambers.

Let N be `Affine.minusCount Affine.equalCounts`, the count in the
one-nest, three-direction row. In `ExactOneBound261.lean`,
`Chambers.reduced_count` proves **B₂ = 125 + 4N**. Lean proves
N ≥ 34. Equality B₂ = 261 is equivalent to N ≤ 34.
In `LastRows261.lean`, `Chambers.exact_iff_last_rows` makes this
upper bound equivalent to bounds of 14, 14 and 6 on the normalized
layers with one, two and three cycles respectively. Matching lower
bounds for each layer are proved. The three upper bounds in this
single family remain open. `Chambers.gap261` in `LastGap261.lean` proves that if the count exceeds
261, it is at least 265.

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
* `LastRows261.lean` proves `OneOrbit.Plus.exact_seven`. With one
  direction at infinity, the single-cycle layer has exactly seven
  normalized chambers. The critical case has two sources and two
  saddles. `HoldGate261.lean` reaches a vanishing first focal quantity
  or the angular discriminant. `HoldLevel261.lean` handles a
  simultaneous event. `WallMax261.lean` uses a maximum over a compact
  family of fields with a double angular root. A variation checked in
  `HoldCube261.lean` and `WallPulse261.lean` rules out a terminal
  maximum with strictly negative first focal quantity.
* `ReedSingleEnd261.lean` proves `Sct.singles_count`. For three
  directions, a single finite saddle and a single source, there is
  just one normalized chamber with one cycle.
* `AscendDuets261.lean` proves `Ascend.Duets.three_dual_upper`.
  For three directions and three cycles in two nests, there is at
  most one normalized chamber for each marked nest size. The lower
  bounds in `Dual.eight_minus` come from representatives with both
  sizes. `AscendEachEight261.lean` completes coverage of the 1+1 case.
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

## Compactness in the three-direction family

`TridentTight261.lean` proves `Ascend.Basin.Vale.index_tight`. For a
converging sequence of normalized three-cycle nests satisfying the
hypotheses of `Ascend.Basin.Parcel`, the middle ray radius has a
subsequence converging to a periodic return or to radius zero at an
equilibrium of trace zero. The conclusion applies to either sign of
the chart parameter q. For negative q, `TridentClock261.lean` bounds
the period of a nonrepelling cycle away from the equilibrium.
`TridentBranch261.lean` and `TridentSafe261.lean` exclude a closed
chain at the boundary where the oblique transverse constant vanishes.
The middle-radius theorem leaves open what happens to the outer orbit.

Two supplementary estimates concern the outer return. `Crest.tube`
in `CrestTube261.lean` bounds the slopes of the chords from an upper
equilibrium to every point of a lower cycle, uniformly as the parameters
move. `Lag.barrier` in `LagBarrier261.lean` gives a sufficient condition
for a positive return displacement farther out. It uses a deformation
of an earlier orbit as a boundary and follows the new flow backward.
Its boundary-crossing hypotheses still need to be established for the
motions used in the chamber count.

The report also gives the statements of the partial upper bounds and
connection tests in `SkiesMiddlePaired261.lean`, `ShoalRow261.lean`
and `InletFloor261.lean`. The connection results in `SkiesMiddleDouble261.lean`
and `InletBay261.lean` extend two of these tests. These apply to subsets of the remaining family.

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

The audit checked 47,047 local declarations, including 34,849 theorems.
The 2,739 source modules include the audit. The last build compiled 105
modules and reused 2,634 artifacts whose source, dependency and object
hashes matched receipts from previous isolated builds. The independent
`leanchecker --fresh Audit261` run replayed the full dependency closure.
The [report](checked.txt) includes the statements and axiom dependencies
of the main theorems. The SHA-256 digest of the replay inputs is

```
f145409d42a95c9d115ff330d6eba42f5160e478660185bf8d3decd77b7ace00
```

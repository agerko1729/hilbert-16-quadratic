# Cycle chambers of planar quadratic fields

## Result

This source package establishes **at least 261 connected components**. It leaves
the equality open in Lean. The conclusion of `Chambers.lower261` is
`261 ≤ Chambers.B2`, with no hypotheses. The type of `Chambers.ExactCount`
is `Prop`. Its definition records the desired equality. In `CrestThree261.lean`, `Chambers.two_rows` proves
**B₂ = 149 + 4(N₁ + N₂)**. Each Nᵢ counts normalized chambers
with three directions at infinity and exactly i periodic orbits, all
in one nest. Lean proves N₁ ≥ 14 and N₂ ≥ 14. The theorem
`Chambers.exact_iff_pairs` shows that just the two matching upper
bounds are necessary and sufficient for the requested equality.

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
bounds for each layer are proved. The three-cycle layer has exactly **6**
normalized chambers by `Chambers.three_nested`. With weight four
this settles another 24 full chambers. `Chambers.gap261` in `LastGap261.lean` proves that if the count exceeds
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
  reaches the trace-zero surface. The combined argument in
  `CrestThree261.lean` covers the other charts.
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

For the outer orbit, `Crest.tube` bounds the slopes of chords from an
upper equilibrium to a lower cycle. `Lag.barrier` uses a deformed
orbit as a boundary and follows the new flow backward. `CrestResolve261.lean`
constructs a deformation from a scalar function by a formula that
also works at a simple saddle. `CrestMotion261.lean` gives the crossing
test for a converging family. The three applications in `CrestThree261.lean`
complete the proof of `Chambers.Ascend.Basin.Vale.three_connected`,
which supplies coverage for the triple nests.

## Access to the three-saddle family

`CornersRows261.lean` proves that every occupied chamber with three
finite saddles has a representative in one of the two normalized
families, allowing the indicated changes of orientation and time.
In the family with opposite damping roots, suppose the marked
equilibrium is a sink and there are two cycles.
[JettyDoubleAccess261.lean](JettyDoubleAccess261.lean) proves that the
chamber approaches a field with zero marked trace, vanishing first
focal coefficient and strictly negative second focal coefficient.
Along a subsequence both return radii tend to zero. There is no
periodic orbit at the limit. A circuit at the limit is still possible
in this theorem.

The proof holds q and C fixed and minimizes A on the part of the
chamber containing the two cycles. `JettyContacts261.lean` proves
that a strong sink at the minimum would have a unique neutral
orbit and a circuit. `JettyMoor261.lean` turns this circuit into
a homoclinic orbit in affine time. `JettyChoice261.lean` applies
the return comparisons in `ChamberNegativeAction.path` to the
physical return and the two saddle branches. It obtains two
variations decreasing A, with opposite signs for the derivative of
the saddle separation. `JettyCrossing261.lean` rules out a minimum
on either side of the separation. `JettyCollapse261.lean` and
`JettyWeak261.lean` identify the surviving alternative. The next
step removes the possible obstruction from a circuit at the limit.

[DeltaBay261.lean](DeltaBay261.lean) proves
`Chambers.Jetty.negative_sink_pair`. Any two fields in this
opposite-root family with the stated sink and two-cycle conditions
are joined in U. This proves the required connectivity for that
part of the three-saddle case.

1. `JettyLabel261.lean` records which chamber approaches a given
   weak focus with both return radii small. `JettyLocal261.lean`
   proves local uniqueness away from circuits.
2. `JettyTilt261.lean` identifies the manuscript’s splitting
   integral with the derivative of the actual saddle separation.
   `JettyReach261.lean` continues the chamber to arbitrarily large A
   at fixed q, with C bounded below by its starting value.
3. `DeltaLoop261.lean` constructs the two rescaled saddle branches
   from a circuit at such a limit. For a positive limit of 1/√C,
   `DeltaUpstream261.lean` rules out the rising branch.
   `DeltaMoment261.lean` and `DeltaCape261.lean` rule out simultaneous
   limits 1/√C → 0 and 1/A → 0 by bounding the difference of the
   squared branch speeds. This proof avoids the manuscript’s
   estimates of saddle passage times at that corner.
4. `DeltaTube261.lean` makes the exclusion uniform by compactness.
   At a common sufficiently large A, the same chamber is reached
   throughout a connected region of the remaining parameters.

There are also new results for other equilibrium configurations.
`LagoonSame261.lean` covers the single-cycle sink cases on the
same side of the cut in the four-equilibrium chart of degree zero.
`LagunaEmber261.lean` and `LagunaRally261.lean` join the indicated
single-cycle source fields with equilibria on opposite sides.
`AscendDuneHarbor261.lean` and `AscendDuneGullyEnd261.lean` connect
two of the source cases with two finite equilibria and leading
degree two. `SkiesCoastArrival261.lean` takes the indicated sources
and sinks to zero trace in the four-equilibrium case of degree two.
The [report](checked.txt) gives the precise hypotheses.

## Pairs of small cycles with three finite saddles

[RockModes261.lean](RockModes261.lean) proves the trichotomy for
pairs in the chart with two positive damping roots. A strong sink
must satisfy the strict bounds in `Rock.Upper`.
[RockSimple261.lean](RockSimple261.lean) proves that two separated
strict changes of sign of the return displacement suffice for two
simple cycles and membership in U throughout the indicated charts.

[ReefForm261.lean](ReefForm261.lean) fixes the marked equilibrium
at (−1, 1) and the second component of the field at xy + 1.
[ReefDomain261.lean](ReefDomain261.lean) gives three convex regions
on the locus where the trace and first focal coefficient vanish.
The sign of the second coefficient is strict on each one.
[ReefConnect261.lean](ReefConnect261.lean) joins the chambers that
approach the region from the side with two small cycles.
[ReefBridge261.lean](ReefBridge261.lean) joins two of those regions
after the specified reflection and time reversal. It transports
periodic orbits by a change of coordinates at a tie between
angular directions. [ReefRecruit261.lean](ReefRecruit261.lean)
transfers the local result to either of the original families.

[SurgeBasin261.lean](SurgeBasin261.lean) proves `sink_class` and
`sink_access`. They cover the entire two-cycle positive-root sink
family. The proof minimizes a function with compact sublevel sets.
[SurgeRide261.lean](SurgeRide261.lean) handles strict outward returns.
[SurgePulse261.lean](SurgePulse261.lean) gives a variation that strictly
increases displacement at a neutral contact.

[SpringAccess261.lean](SpringAccess261.lean) reduces all three remaining
source cases in this sector to a single test, `Rock.Spring.Finish`.
Unconditionally, `visits` joins each such field to another in the family
with a finite saddle of positive trace satisfying a strict angular
inequality. The proof excludes loss of a cycle at a neutral contact,
at a saddle of zero trace, or at the marked equilibrium without
reaching such a saddle. The implication `upper` gives the desired
bound of three normalized chambers if `Finish` holds.

[HingeAligned261.lean](HingeAligned261.lean) shows that only the chosen
saddle can occur as a limit of points on surrounding periodic orbits.
[HingeRoof261.lean](HingeRoof261.lean) bounds the number of such orbits
by two when the marked trace is positive. [HingeMarch261.lean](HingeMarch261.lean)
proves that regular members of a connected family in `Hinge.Patch`
belong to the same chamber. The proof allows the family itself to pass
through exceptional fields. It uses translations of small segments
that keep their homogeneous terms fixed. [HingeRoute261.lean](HingeRoute261.lean)
proves the terminal interval criterion for two sign changes along
strictly turning paths. These results hold without assuming `Finish`.

For a single cycle with three finite saddles,
[MarinaPort261.lean](MarinaPort261.lean) gives an entry theorem for
every chamber. [BeaconPilot261.lean](BeaconPilot261.lean) proves a
strict comparison between variations at a neutral orbit and a homoclinic
loop under its stated parameter and moment conditions.

For leading degree +2 with two finite equilibria,
[AscendDunePitchEnd261.lean](AscendDunePitchEnd261.lean) proves a strict
lower estimate for the variation used at a neutral contact. With four
equilibria, [SkiesBirchSource261.lean](SkiesBirchSource261.lean)
gives a one-cycle access theorem under the hypotheses of `reached`.

[SkiesLarchSink261.lean](SkiesLarchSink261.lean) treats the negative
sink case with four finite equilibria. [QuayEnd261.lean](QuayEnd261.lean)
and [AscendDuneKnobEnd261.lean](AscendDuneKnobEnd261.lean) give further
continuation results in the one-cycle and two-equilibrium problems.

[HingeWeak261.lean](HingeWeak261.lean) and
[HingePort261.lean](HingePort261.lean) take the two-cycle source
problem with three finite saddles to the marked trace-zero section.
[HingeOreEdges261.lean](HingeOreEdges261.lean) proves the five strict
inequalities describing the eligible section in secant coordinates.
[HingeOreTravel261.lean](HingeOreTravel261.lean) transports the
chamber labels into these coordinates.
[HingeOreDim261.lean](HingeOreDim261.lean) proves the covering
result for a nonpositive first focus coefficient and an inward return.
It uses two connected parameter regions and [two rational
examples](HingeOreSamples261.lean).

The [three-saddle proof](HingePierEnd261.lean) covers all two-cycle
fields with one nonsaddle and three finite saddles. A missed class
would give a weak pair in the opposite-root family. A limiting field
minimizing the parameter A still has a periodic orbit. At a neutral
orbit the [strict return comparison](HingePierKite261.lean)
gives an inward return at a smaller A. A
[second comparison](HingeGustStamp261.lean) puts this field in the
closure of the missed classes, contradicting minimality. The
[one-saddle proof](SkiesPoplarDoubles261.lean) covers pairs with
three nonsaddles and one finite saddle. Both sectors have at most
three normalized chambers each.

[SkiesAshWall261.lean](SkiesAshWall261.lean) connects source pairs
meeting the indicated weak section. [AscendDuneBoomEnd261.lean](AscendDuneBoomEnd261.lean)
proves approach to a repelling weak focus in the larger-source pair
sector with negative θ. [PorticoColour261.lean](PorticoColour261.lean)
provides an exclusion criterion in the one-cycle analysis.

## Two finite nonsaddles

For one cycle about a sink, `ZephyrFolds261.lean` varies the horizontal
equation by a multiple of the vertical one and rescales the chart.
This path reaches a weak focus or a neutral return with nonpositive
displacement at all smaller radii. It cannot meet a saddle circuit
first. The proof tracks the two branches through the coordinate change.
In `ZephyrLakeEnd261.lean` the square-root-free criterion for two
equilibria has interval fibers in the position of the weak focus.
It gives access to a known chamber for nonnegative first coefficient
when q > 1/3 or (1 + 2q)(1 + A) < 5. In `ZephyrGlenHome261.lean`
the negative-coefficient case follows an explicit curve in A and β
up to the first vanishing. A strict differential inequality on the
other half-plane and a trapping curve exclude loss of either mark
and a circuit, respectively.

The ordered source case for two cycles is proved in
`AscendDuneRillEnd261.lean`. The sink cases remain open.

## Remaining upper bounds

`Last.tally i a b` counts normalized components met by fields with
i cycles in one nest, a nonsaddle finite equilibria and b finite saddles.
`CrestFour261.lean` proves that the four starred estimates in
the table are sufficient for B₂ = 261. Each star marks an **open**
upper bound in this snapshot.

| Nonsaddles | Saddles | One cycle | Two cycles |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 2 |
| 2 | 0 | ≤ 2 * | ≤ 2 * |
| 3 | 1 | ≤ 4 * | ≤ 3 |
| 2 | 2 | ≤ 6 | ≤ 4 |
| 1 | 3 | ≤ 1 * | ≤ 3 |

`InletEnd261.lean` proves the unstarred bound for two nonsaddles,
two saddles and two cycles. [WakeEnd261.lean](WakeEnd261.lean)
proves `Sct.Inlet.singles_count` for one cycle with the same equilibrium
counts. The stars are hypotheses of `Last.four_bounds`. The theorems `lower261`, `three_nested`
and `two_rows` have no hypotheses.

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

The audit checked 76,385 local declarations, including 51,695 theorems.
The 4,513 source modules include the audit. The last build compiled 157
modules and reused 4,356 artifacts whose source, dependency and object
hashes matched receipts from previous isolated builds. The independent
`leanchecker --fresh Audit261` run replayed the full dependency closure.
The [report](checked.txt) includes the statements and axiom dependencies
of the main theorems. The SHA-256 digest of the replay inputs is

```
8f53099f61e7655d1e5f2df9edbf861e31a355cbca12161e9bb09c11f9de2d93
```

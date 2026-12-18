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
* For one cycle and an empty sink in the same four-equilibrium family,
  `SingleLimit261.lean` reaches a simple Hopf point without any exterior
  cycle or saddle circuit. `SingleMain261.lean` connects the nonsplit
  part of that weak-focus family. `SingleReduce261.lean` reduces the
  remaining case to an explicit family of weak foci with two saddles.
  `RichCompare261.lean` rules out a first contact on the active side
  under the stated hypotheses on the secant path. The endpoint and
  coverage of this family are still open in this snapshot.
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

The audit checked 29,804 local declarations, including 22,275 theorems.
The 1,800 source modules include the audit. The last build compiled 81
modules and reused 1,719 artifacts whose source, dependency and object
hashes matched receipts from previous isolated builds. The independent
`leanchecker --fresh Audit261` run replayed the full dependency closure.
The [report](checked.txt) includes the statements and axiom dependencies
of the main theorems. The SHA-256 digest of the replay inputs is

```
aba633a9a06820980c32a27e2269ed12dee152eee8f1b6e1794b9931c1d67b51
```

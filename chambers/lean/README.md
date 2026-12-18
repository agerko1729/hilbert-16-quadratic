# Cycle chambers of planar quadratic fields

## Result

This source package establishes **at least 261 connected components**. It leaves
the equality open in Lean. The conclusion of `Chambers.lower261` is
`261 ≤ Chambers.B2`, with no hypotheses. The type of `Chambers.ExactCount`
is `Prop`. Its definition records the desired equality. The declaration
`Chambers.exact_iff_occupied` reduces that equality to four explicit coverage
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

| Parameter set | Checked lower bound | Weight |
|---|---:|---:|
| No periodic orbit | 39 | 1 |
| One occupied nest, one angular direction | 13 | 4 |
| One occupied nest, three angular directions | 34 | 4 |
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
`ExactRest261.lean` removes that bound from the equivalence. The other
four upper bounds remain open in this snapshot. Jointly they would show that the representatives
exhaust the components. Local constancy of the orbit counts does not give
that exhaustion.

## Partial coverage of the occupied families

* `BinestExact261.lean` counts 2 and 1 normalized components with two
  occupied nests and leading degree zero. Their weighted total is 6.
* `BautinEight261.lean` proves an upper bound of 8 on components
  attached to a regular marked third-order weak focus in the specified
  orientation. This alone does not show that all triple nests are attached.
* `OneStrongClean261.lean` excludes neutral contacts under robust
  persistence in the one-direction rectangular chart, with its stated
  coefficient restrictions. `OneNarrow261.lean` gives uniqueness under
  the opposite-trace condition. `EllipticAccess261.lean` proves access
  to a weak endpoint from a single occupied source with one orbit in
  the one-direction, degree-zero sector.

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

All 782 modules were built from source against the pinned development.
The build resumed after an interruption, reusing 549 artifacts whose source,
dependency and object hashes matched the receipts of the same isolated build.
The remaining 233 modules, including the audit, were compiled in the final
run. The audit checked 14,239 local declarations, including 10,765 theorems.
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
The full dependency closure passed `leanchecker --fresh Audit261`.
The [report](checked.txt) includes the statement and axiom dependencies of
the main theorems. The replay script hashes the source inputs as

```
37c4b0b829297c882d1a762ce7670343f5e864d2c134e7aec3aeddbeb6ca7b04
```

This snapshot supersedes a development archive with a module name collision.
The separate modules are `TiltThird261.lean` and `TripleThird261.lean`.

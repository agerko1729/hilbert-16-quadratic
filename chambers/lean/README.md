# The 261 quadratic cycle chambers in Lean

The entry point is [Exact261.lean](Exact261.lean). Its three theorems
have no hypotheses. The first is

```lean
Chambers.exact261 : Chambers.B2 = 261
```

`components261` spells out the closed event set in this equality.
`enumeration261` gives the existence of a bijection from the connected
components to `Fin 261`. The [verification record](checked.txt) prints
the definitions, theorem types, axiom dependencies and replay result.

## What is counted

[Field261.lean](Field261.lean) gives the field in the ordered basis
`1, x, y, x², xy, y²` for each velocity component. Its coefficient space
is `Fin 12 → ℝ` with the product topology. In [Problem261.lean](Problem261.lean)
the dynamics take place on the closed northern hemisphere of the
Poincaré sphere. Antipodal points at infinity remain distinct. The
discriminant is the closure in coefficient space of the union of fields
with any of the following events.

* A nonhyperbolic equilibrium in the affine plane or at infinity.
* A nonconstant periodic orbit whose transverse multiplier after one
  traversal equals one.
* A nonempty closed directed chain of saddle connections, possibly a
  single homoclinic loop. The connecting arcs can run along the equator.

The complement `U` is open. Every field in it has degree two.
`B2` is `Cardinal.mk (ConnectedComponents U)`, with no assumption of
finiteness. The count is in full coefficient space. An open saddle
connection is allowed. The result gives no count of isotopy classes
of complete separatrix configurations.

## Distribution and representatives

[ChambersByCount261.lean](ChambersByCount261.lean) proves
`components_by_count` and `level_components_by_count`. The first groups
the components of `U` by the number of distinct periodic orbit images.
The second takes components of each level set directly.
[ChamberLevel261.lean](ChamberLevel261.lean) proves that inclusion of the
level set induces a bijection between the two sets of components.

| Periodic orbits | 0 | 1 | 2 | 3 | 4 | All other counts |
|---|---:|---:|---:|---:|---:|---:|
| Components | 39 | 84 | 98 | 32 | 8 | 0 |

[IntegralCoverage261.lean](IntegralCoverage261.lean) proves that there
are 261 integer fields in `U` such that every field in `U` can be joined
by a path in `U` to exactly one of them. The proof uses openness,
rounding and positive time scaling. It gives no particular list of
integers or bound on their size. The manuscript's specific coefficients,
cube radius and numerical portraits are outside the scope of this replay.

## Counting argument

[Physical261.lean](Physical261.lean) relates the variational test to
a genuine return of derivative one. [CycleCount261.lean](CycleCount261.lean)
identifies periodic orbit images with the lifted affine cycles on `U`.
[ClosedEvents261.lean](ClosedEvents261.lean) proves the event set is
already closed. [NoEscape261.lean](NoEscape261.lean) proves local
constancy of the number of periodic orbits.

A nest consists of the cycles surrounding a given equilibrium.
[Expansion261.lean](Expansion261.lean) proves `Affine.normalized_count`.
The occupied rows use a marked equilibrium and take account of cyclic
permutation of the three directions at infinity on components. The
weights recover the count in full coefficient space, accounting for the
choices of occupied nest, orientation and time direction.

| Occupied nests | Projective directions at infinity | Count | Weight | Full count |
|---:|:---:|---:|---:|---:|
| 0 | 1 or 3 | 39 | 1 | 39 |
| 1 | 1 | 13 | 4 | 52 |
| 1 | 3 | 34 | 4 | 136 |
| 2 | 1 | 9 | 2 | 18 |
| 2 | 3 | 8 | 2 | 16 |
| | | | **Total** | **261** |

[Sum261261.lean](Sum261261.lean) proves a separate lower bound from
representatives and invariants distinguishing their chambers.
[EmptyExact261.lean](EmptyExact261.lean) settles the empty row.
[ExactOneBound261.lean](ExactOneBound261.lean) settles the one-direction
single nest, and [ExactTwoBounds261.lean](ExactTwoBounds261.lean)
settles both two-nest rows.

Let Nᵢ be the normalized count in the one-nest, three-direction row
with i cycles. [CrestThree261.lean](CrestThree261.lean) gives N₃ = 6
and **B₂ = 149 + 4(N₁ + N₂)**. Each of N₁ and N₂ is at least 14. The
table gives the matching upper estimates by number of finite equilibria.
[LastTypes261.lean](LastTypes261.lean) exhausts the types.
[LastAdd261.lean](LastAdd261.lean) uses subadditivity on the sets of
components met by the fields of each type.

| Finite nonsaddles | Finite saddles | One cycle | Two nested cycles |
|---:|---:|---:|---:|
| 2 | 0 | [2](ZephyrWaveFinal261.lean) | [2](AscendDuneDoubleBound261.lean) |
| 1 | 1 | [1](LastAdd261.lean) | [2](LastAdd261.lean) |
| 3 | 1 | [4](SkiesHazelSingles261.lean) | [3](SkiesPoplarDoubles261.lean) |
| 2 | 2 | [6](WakeEnd261.lean) | [4](InletEnd261.lean) |
| 1 | 3 | [1](PorticoDone261.lean) | [3](HingePierEnd261.lean) |
| | **Total** | **14** | **14** |

[CrestLastTwo261.lean](CrestLastTwo261.lean) assembles the estimates
for all but the first row into a theorem with two hypotheses.
[Exact261.lean](Exact261.lean) supplies both proofs.
[ChambersLastTable261.lean](ChambersLastTable261.lean) also proves
equality in every entry of the table.

## Selected continuation arguments

* [CrestMotion261.lean](CrestMotion261.lean) uses a deformed outer
  boundary to obtain a displacement test even when an orbit approaches
  a saddle. [JettyChoice261.lean](JettyChoice261.lean) treats return
  comparisons for the family with three finite saddles.
* [ZephyrWaveBluff261.lean](ZephyrWaveBluff261.lean) extracts a limiting
  return for a sequence with maximal limiting first coordinate.
  [ZephyrWaveLight261.lean](ZephyrWaveLight261.lean) handles a weak
  focus. [ZephyrSpire261.lean](ZephyrSpire261.lean) and
  [ZephyrWaveShoot261.lean](ZephyrWaveShoot261.lean) control a neutral
  return of positive radius without a circuit, including cubic contact.
* [ZephyrSpireMixed261.lean](ZephyrSpireMixed261.lean) proves that the
  radial second derivative is strictly negative at the relevant neutral
  contact in the presence of a circuit.
  [ZephyrWaveReady261.lean](ZephyrWaveReady261.lean) and
  [ZephyrWaveRun261.lean](ZephyrWaveRun261.lean) use this to continue
  the fold past the proposed maximum.
* [ZgladeEnd261.lean](ZgladeEnd261.lean) treats simultaneous events
  when two orbits shrink. [DuneFirEnd261.lean](DuneFirEnd261.lean)
  joins the resulting weak-focus families.

## Reproduction

Use a clean Linux checkout of
[agerko1729/hilbert-16-quadratic](https://github.com/agerko1729/hilbert-16-quadratic/tree/6d37592575d94f88fe62dfdfc4c5bff25506a7fd)
with Lean 4.35.0, Lake and Python 3.10 or later. The upstream manifest pins
mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run the following from an
empty directory. The second checkout isolates the upstream build from the
chamber sources. To reproduce a specific released snapshot, check out its
commit in `chamber-main` before running the script.

```sh
git clone https://github.com/agerko1729/hilbert-16-quadratic.git chamber-main
git -C chamber-main worktree add --detach ../quadratic-base 6d37592575d94f88fe62dfdfc4c5bff25506a7fd
cd quadratic-base
lake exe cache get
lake build
lake env python3 ../chamber-main/chambers/lean/replay.py --fresh -j 2 --report run.txt
```

If using the ZIP, substitute the path to the extracted `replay.py`.
By default, every local module is compiled from source. This large build
can take hours. Reduce `-j` to 1 if memory is limited.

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

The audit checked 83,105 local declarations, including 54,358 theorems.
The report gives the types and axiom dependencies of 542 selected
declarations, starting with the count, its distribution and integer
representatives. The 4,854 source modules include the audit.

For the recorded run the script rebuilt the audit and reused 4,853
compiled modules from earlier local builds. It matched the source and
dependency digests and checked the object files against their receipts.
`leanchecker --fresh Audit261` then replayed the full dependency
closure. The [record](checked.txt) includes the result and both input
digests. The SHA-256 digest over local Lean files and `replay.py` is

```
ef6a22946d1c29d1dd4ff8bc66d1c6dedbfe0c1781ea09cebf45a62229e6927f
```

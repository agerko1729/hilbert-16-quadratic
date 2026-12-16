# H(2) = 4 for the quadratic case of Hilbert’s sixteenth problem

*Four Limit Cycles for Planar Quadratic Vector Fields* (2026).

**[Read the paper (PDF, 381 pages)](paper.pdf)** · [Download the PDF](paper.pdf?raw=true) · [LaTeX source](arithmetic/paper.tex)

## 261 cycle chambers of planar quadratic fields

[Chamber manuscript (PDF)](chambers/paper.pdf) · [LaTeX and data](chambers/source.zip) · [Lean theorem](chambers/lean/Exact261.lean) · [Replay instructions](chambers/lean/README.md) · [Verification record](chambers/lean/checked.txt)

[261 phase portraits (PDF)](chambers/portraits.pdf) · [Guide and page index](chambers/atlas/)

**The complement of the cycle discriminant has exactly 261 connected
components** in the space of twelve real coefficients. The
[definition](chambers/lean/Problem261.lean) excludes nonhyperbolic
equilibria, periodic orbits of transverse multiplier one and nonempty
closed directed chains of saddle connections on the compactified disk.
Open connections are allowed.

| Periodic orbits | 0 | 1 | 2 | 3 | 4 | Total |
|---|---:|---:|---:|---:|---:|---:|
| Components | 39 | 84 | 98 | 32 | 8 | **261** |

The Lean proofs of the [total](chambers/lean/Exact261.lean) and
[distribution](chambers/lean/ChambersByCount261.lean) passed
`leanchecker --fresh`. See the [chamber project](chambers/) for
scope and downloads. The Palomar record below covers the earlier
limit-cycle results only.

## Limit cycles

The second part of Hilbert’s sixteenth problem asks for a bound on the number
of limit cycles of a planar polynomial vector field in terms of its degree,
and for their possible relative positions. This Lean project gives the sharp
bound for degree at most two and the arrangement at equality.

[Palomar, PALOMAR-2026-12-14-000041 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000041&version=1)
records the [verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/48969570723)
of the three Lean theorems at [commit `01071278`](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71).
The manuscript and its [Python checks](arithmetic/) were added later and
are outside the scope of that verification.

The paper gives the main argument in four steps on page 371. For the
individual results, see the guide on page 18. Section 16.5 (page 375)
discloses the use of AI in the proof and code. Paths to Python files in
the paper are relative to [`arithmetic/`](arithmetic/). References to
`lean/` and its HTML guides describe the earlier Lean 4.30.0 package.

## Read the statement

[Challenge.lean](Challenge.lean) imports only Mathlib. Its three theorems in
`QuadraticODE.Palomar` correspond to Theorem 1.1 and Corollary 1.2 of
*Four Limit Cycles for Planar Quadratic Vector Fields*.

| Theorem | Claim |
| --- | --- |
| `bound` | At most three limit cycles enclose any one equilibrium. At most four occur in the plane. If there are four, exactly two equilibria have nonempty nests, which partition the cycles into groups of three and one. Some field attains four. |
| `hilbert_number_eq_four` | The supremum of the cycle count over all pairs of real polynomials of total degree at most two is four. |
| `corollary_1_2` | Write the field as $Q(z)+Lz+b$, with $Q$ homogeneous quadratic. If $\det DQ(z)\le 0$ at some $z\ne 0$, the whole plane contains at most three limit cycles. |

A limit cycle is the image of a nonconstant periodic solution. It must have an open
neighbourhood that meets no other such image. For quadratic fields,
[CycleIsolation.lean](FourCycles/CycleIsolation.lean) proves equivalence with
the existence of a neighbourhood containing no other **entire** periodic
image. A cycle belongs to the nest of an equilibrium if the equilibrium lies
in a bounded connected component of the complement of that cycle.

Each image counts once, regardless of parametrization or multiplicity.
`Set.encard` counts an infinite family as infinity. The bounds cover
degenerate fields and nonhyperbolic cycles. The corollary uses six real
coefficients per component in the order $x^2,xy,y^2,x,y,1$.
[PolynomialField.lean](FourCycles/PolynomialField.lean) relates this
representation to the polynomial one. The statements do not address higher
degrees or the first part of Hilbert’s sixteenth problem.

## Proof and context

[Main.lean](FourCycles/Main.lean) assembles the upper bound from four steps.

1. [Reduction](FourCycles/SignedReduction.lean) takes a putative set of four
   cycles in one nest to a normalized family.
2. [Selection](FourCycles/SelectionProof.lean) varies the field within that
   family. It gives a periodic orbit at which the forward return displacement
   and its first two derivatives vanish and its third derivative is nonpositive.
3. [Single-orbit comparison](FourCycles/PhysicalFlights.lean) forces the
   third derivative at that same orbit to be strictly positive.
4. With four cycles in one nest excluded, the
   [distribution law](FourCycles/DistributionProof.lean) and the bound of two
   occupied nests give the global bound and the configuration at equality.

[Conclusion.lean](FourCycles/Conclusion.lean) translates the results to the
definitions used in the Challenge.

Chen and Wang (1979) and Shi (1980) constructed four-cycle examples. Bamón proved finiteness
for each quadratic field. Huang and Reyn recorded the conjecture of a uniform
bound of four with distribution (3,1). Zegeling treated the two-nest law.
Gaiko and Pedregal also proposed global bounds. The Lean proof assumes none of
these results. [The metadata](formalization.yaml) gives the references, the
earlier Lean version, AI assistance and review status.

The printed proof invokes Galias and Tucker for attainment. The rational
witness in [Shi.lean](FourCycles/Shi.lean) changes the coefficients and adds
$-\nu y(y-1)$ to the equation for $y$. Lean proves isolation of three cycles
in nested annuli and of a fourth in a disjoint region about the second
equilibrium. See [FourLower.lean](FourCycles/FourLower.lean). For compactness, Lean bounds
diameter and period in the plane, while the manuscript works on the Poincaré
hemisphere. Section 16.4 describes further differences. The manuscript’s
Python calculations are separate from the Lean proof. The Lean terms include
polynomial sign checks and rational interval bounds. They do not import
results of those Python calculations.

## Check the proof

With Git and elan installed, run these commands from the project root.
Lean 4.35.0 and the exact Mathlib revision are pinned in the project files.

```sh
lake exe cache get
lake build +Challenge +Solution
lake env leanchecker --fresh Solution
```

The [Comparator configuration](comparator.json) names the three theorems to
check. In [Challenge.lean](Challenge.lean), each `sorry` lets Lean read a
statement without a proof. [Solution.lean](Solution.lean) imports
`FourCycles` and supplies the proofs in a separate environment. Comparator
checks that the statements and the definitions they use agree. It permits
only `propext`, `Quot.sound` and `Classical.choice` in the proofs. Depending
on a `sorry` would introduce the forbidden axiom `sorryAx`.

For Palomar’s full mechanical check, run the
[manual preflight workflow](.github/workflows/palomar-preflight.yml) on the
public commit to be reviewed and inspect the report. The workflow does not
register a result.

The optional [coefficient formulation](Coefficients.lean) gives both
bounds and attainment using twelve real coefficients. Check it separately
with `lake env lean Coefficients.lean`.

The [five-parameter family](FourCycles/RationalModuli.lean) describes
quadratic fields near the modified Shi example. The default build skips
these modules. To check them alongside the main proof, run

```sh
lake --rehash build +Challenge +Solution +FourCycles.RationalModuli
```

The [0BSD license](LICENSE) covers the software. The manuscript
(`paper.pdf` and `arithmetic/paper.tex`) is outside the scope of that license.

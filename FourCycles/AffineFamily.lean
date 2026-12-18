module

public import FourCycles.HyperbolicApproximation
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

/-!
# A three-parameter search with fixed divergence

Write ρ = div F. Varying the affine function a in F + J ∇(aρ)
leaves the quadratic part, ρ, and the normal velocity on {ρ = 0}
unchanged. The family is closed under the perturbations of Lemma 2.3.
Consequently the supremum of the cycle count on any open parameter
set is unchanged by requiring rational parameters and hyperbolic cycles.
-/

namespace FourCycles.AffineFamily
open Filter Set Retention
open scoped Topology
noncomputable section

abbrev Parameter := Fin 3 → ℝ

def affine (p : Parameter) : Affine := ⟨p 0,p 1,p 2⟩

def family (F : Field) (p : Parameter) : Field := perturb F (affine p) 1

theorem quad (F : Field) (p : Parameter) : (family F p).quad = F.quad := rfl

theorem zero (F : Field) : family F 0 = F := by
  simp [family,affine,perturb,Affine.perturb,vx,vy,Affine.add,Affine.scale]

theorem div (F : Field) (p : Parameter) : divergence (family F p) = divergence F := by
  have h : (vx F (affine p)).x + (vy F (affine p)).y = 0 := by
    dsimp [vx,vy,Affine.add,Affine.scale]
    ring
  unfold family perturb Affine.perturb divergence
  dsimp
  congr 1
  linear_combination h

theorem trace (F : Field) (p : Parameter) : (family F p).trace = F.trace := by
  funext z
  rw [← divergence_eval,div,divergence_eval]

/-- Velocity in the direction of the (unnormalized) normal to {ρ = 0}. -/
def normal (F : Field) (z : Plane) : ℝ :=
  (divergence F).x * (F.eval z).1 + (divergence F).y * (F.eval z).2

theorem normal_change (F : Field) (p : Parameter) (z : Plane) :
    normal (family F p) z = normal F z +
      ((divergence F).y * p 0 - (divergence F).x * p 1) * F.trace z := by
  unfold normal
  rw [div,family,perturb_eval,one_smul,← divergence_eval]
  dsimp [direction,vx,vy,Affine.add,Affine.scale,Affine.eval,affine]
  ring

theorem normal_fixed {F : Field} {z : Plane} (hz : F.trace z = 0) (p : Parameter) :
    normal (family F p) z = normal F z := by
  rw [normal_change,hz,mul_zero,add_zero]

/-- Taking another step stays in the same three-parameter family. -/
theorem step (F : Field) (p : Parameter) (a : Affine) (t : ℝ) :
    perturb (family F p) a t = family F (p + t • ![a.x,a.y,a.c]) := by
  unfold perturb vx vy
  rw [div]
  simp [family,affine,perturb,Affine.perturb,vx,vy,Affine.add,Affine.scale]
  and_intros <;> ring

theorem continuous (F : Field) : Continuous (fun p => Flow.coefficients (family F p)) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    dsimp [Flow.coefficients,family,perturb,affine,Affine.perturb,vx,vy,Affine.add,Affine.scale] <;>
    fun_prop

/-- Any dense parameter set suffices, even in an arbitrarily small
neighborhood. No assumption on the multiplicities at the starting point. -/
theorem approximate {ι : Type*} {f : ι → Parameter} (hd : DenseRange f)
    {F : Field} {p : Parameter} {n : ℕ} (hn : (n : ℕ∞) ≤ (family F p).cycles.encard)
    {U : Set Parameter} (hu : U ∈ 𝓝 p) :
    ∃ i, f i ∈ U ∧ (n : ℕ∞) ≤ (family F (f i)).hyperbolicCycles.encard := by
  obtain ⟨a,ha⟩ := hyperbolic_line hn
  let q : ℝ → Parameter := fun t => p + t • ![a.x,a.y,a.c]
  have hq : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 p) := by
    have h : Continuous q := by unfold q; fun_prop
    have h₀ : q 0 = p := by unfold q; rw [zero_smul,add_zero]
    exact h₀ ▸ (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨t,ht,hm⟩ := (ha.and (hq.eventually (eventually_eventually_nhds.mpr hu))).exists
  rw [step] at ht
  have h : ∀ᶠ r in 𝓝 (q t), r ∈ U ∧ (n : ℕ∞) ≤ (family F r).hyperbolicCycles.encard :=
    (show ∀ᶠ r in 𝓝 (q t), r ∈ U from hm).and
      ((continuous F).continuousAt.eventually (hyperbolic_near ht))
  exact hd.mem_nhds h

def real (q : Fin 3 → ℚ) : Parameter := fun i => (q i : ℝ)

theorem dense : DenseRange real :=
  DenseRange.piMap (X := fun _ : Fin 3 => ℚ) (Y := fun _ => ℝ)
    (f := fun _ r => (r : ℝ)) (fun _ => Rat.denseRange_cast)

/-- The search parameter is rational. If F is rational then the resulting
field is rational too. Both suprema count distinct isolated orbits. -/
theorem rational_sup (F : Field) {U : Set Parameter} (hu : IsOpen U) :
    (⨆ p ∈ U, (family F p).cycles.encard) =
      ⨆ q : Fin 3 → ℚ, ⨆ _ : real q ∈ U, (family F (real q)).hyperbolicCycles.encard := by
  apply le_antisymm
  · refine iSup₂_le fun p hp => ENat.forall_natCast_le_iff_le.mp ?_
    intro n hn
    obtain ⟨q,hq,h⟩ := approximate dense hn (hu.mem_nhds hp)
    exact h.trans (le_iSup₂_of_le q hq le_rfl)
  · refine iSup₂_le fun q hq => le_iSup₂_of_le (real q) hq ?_
    exact encard_mono fun _ h => h.1

end
end FourCycles.AffineFamily

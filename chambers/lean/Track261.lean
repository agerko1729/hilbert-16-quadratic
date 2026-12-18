import Problem261
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Strict increase excludes periodic orbits and strictly orders
the limit values at the two ends of a saddle connection. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers

theorem Trajectory.X {f : Coeff} {z : ℝ → Space} (h : Trajectory f z) (t : ℝ) :
    HasDerivAt (fun s => (z s).1.1) (compact f (z t)).1.1 t := by
  simpa using (h.ode t).hasFDerivAt.fst.fst.hasDerivAt

theorem Trajectory.Y {f : Coeff} {z : ℝ → Space} (h : Trajectory f z) (t : ℝ) :
    HasDerivAt (fun s => (z s).1.2) (compact f (z t)).1.2 t := by
  simpa using (h.ode t).hasFDerivAt.fst.snd.hasDerivAt

theorem Trajectory.W {f : Coeff} {z : ℝ → Space} (h : Trajectory f z) (t : ℝ) :
    HasDerivAt (fun s => (z s).2) (compact f (z t)).2 t := by
  simpa using (h.ode t).hasFDerivAt.snd.hasDerivAt

theorem ends_lt {g : ℝ → ℝ} {a b : ℝ} (hs : StrictMono g)
    (ha : Tendsto g atBot (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) : a < b := by
  have h₁ : a ≤ g 0 := le_of_tendsto ha
    ((eventually_le_atBot 0).mono (fun _ h => hs.monotone h))
  have h₂ : g 1 ≤ b := ge_of_tendsto hb
    ((eventually_ge_atTop 1).mono (fun _ h => hs.monotone h))
  exact lt_of_lt_of_le (lt_of_le_of_lt h₁ (hs zero_lt_one)) h₂

theorem ClosedOrbit.no_increase {f : Coeff} {z : ℝ → Space} {T : ℝ}
    (h : ClosedOrbit f z T) (v : Space → ℝ) : ¬ StrictMono (v ∘ z) := by
  intro hs
  have he : z T = z 0 := by simpa using h.periodic 0
  have hh := hs h.pos
  change v (z 0) < v (z T) at hh
  rw [he] at hh
  exact lt_irrefl _ hh

theorem no_circuit_of_increases {α : Type*} [Preorder α] {f : Coeff} (v : Space → α)
    (h : ∀ a b, edge f a b → v a < v b) : ¬ circuit f := by
  have walk : ∀ a b, Relation.TransGen (edge f) a b → v a < v b := by
    intro a b hab
    induction hab with
    | single he => exact h _ _ he
    | tail _ he ih => exact lt_trans ih (h _ _ he)
  rintro ⟨a,ha⟩
  exact lt_irrefl _ (walk _ _ ha)

theorem no_dynamics_on (f : Coeff) (v : Space → ℝ) (hc : ContinuousOn v disk)
    (hm : ∀ z : ℝ → Space, Trajectory f z → StrictMono (v ∘ z)) :
    ¬ neutral f ∧ ¬ circuit f := by
  constructor
  · rintro ⟨z,T,h,_⟩
    exact h.no_increase v (hm z h.toTrajectory)
  · apply no_circuit_of_increases v
    rintro a b ⟨ha',hb',z,hz,ha,hb⟩
    have ea : Tendsto z atBot (𝓝[disk] a) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hz.mem⟩
    have eb : Tendsto z atTop (𝓝[disk] b) :=
      tendsto_nhdsWithin_iff.mpr ⟨hb, Eventually.of_forall hz.mem⟩
    exact ends_lt (hm z hz) ((hc a ha'.1).tendsto.comp ea) ((hc b hb'.1).tendsto.comp eb)

theorem no_dynamics (f : Coeff) (v : Space → ℝ) (hc : Continuous v)
    (hm : ∀ z : ℝ → Space, Trajectory f z → StrictMono (v ∘ z)) :
    ¬ neutral f ∧ ¬ circuit f :=
  no_dynamics_on f v hc.continuousOn hm

theorem mem_of_eventually {f : Coeff} (h : ∀ᶠ g in 𝓝 f, g ∉ events) : f ∈ U := by
  rw [U, discriminant, ← interior_compl]
  exact mem_interior_iff_mem_nhds.mpr h

end Chambers

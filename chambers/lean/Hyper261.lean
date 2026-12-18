import Problem261
import Zeros261
import Mathlib.Tactic.Positivity

/-! Hyperbolicity at all equilibria is an open condition. At infinity
one tests bounded representatives of every nonzero direction. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers

theorem disk_compact : IsCompact disk := by
  have h : IsClosed disk := by
    unfold disk
    have hh : Continuous (fun z : Space => z.1.1^2 + z.1.2^2 + z.2^2) := by fun_prop
    exact (isClosed_eq hh (continuous_const (y := (1:ℝ)))).inter
      (isClosed_le (continuous_const (y := (0:ℝ))) (continuous_snd (X := Plane) (Y := ℝ)))
  apply (isCompact_Icc (α := Space) (a := ((-1,-1),-1)) (b := ((1,1),1))).of_isClosed_subset h
  rintro ⟨⟨x,y⟩,w⟩ ⟨h,hw⟩
  change x^2 + y^2 + w^2 = 1 at h
  change ((-1 ≤ x ∧ -1 ≤ y) ∧ -1 ≤ w) ∧ ((x ≤ 1 ∧ y ≤ 1) ∧ w ≤ 1)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩ <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg w]

theorem leading_of_good_infinity {f : Coeff} (hi : ¬ badInfinity f) : LeadingRegular f := by
  intro p hp h0
  exact hi ⟨p,hp,by simp [ang,h0],Or.inl h0⟩

private lemma infinity_scale (g : Coeff) (p : Plane) (t : ℝ) :
    ang g (t • p) = t^3 * ang g p ∧
    hom g (t • p) 0 = t^2 • hom g p 0 ∧
    turn g (t • p) = t^3 * turn g p := by
  refine ⟨?_,?_,?_⟩
  · simp [ang,hom]; ring
  · ext <;> simp [hom] <;> ring
  · simp [turn]; ring

theorem good_infinity_persists {f : Coeff} (hi : ¬ badInfinity f) :
    ∀ᶠ g in 𝓝 f, ¬ badInfinity g := by
  have ha : Continuous (fun v : Coeff × Plane => ang v.1 v.2) := by
    unfold ang hom; fun_prop
  have hb : Continuous (fun v : Coeff × Plane => hom v.1 v.2 0) := by
    unfold hom; fun_prop
  have hc : Continuous (fun v : Coeff × Plane => turn v.1 v.2) := by
    unfold turn; fun_prop
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ Metric.sphere (0 : Plane) 1,
      ang g p = 0 → hom g p 0 ≠ 0 ∧ turn g p ≠ 0 := by
    apply (isCompact_sphere (0 : Plane) 1).eventually_forall_of_forall_eventually
    intro p hp
    have hp' : p ≠ 0 := by rintro rfl; simp at hp
    by_cases hz : ang f p = 0
    · have h₁ : hom f p 0 ≠ 0 := leading_of_good_infinity hi p hp'
      have h₂ : turn f p ≠ 0 := fun h => hi ⟨p,hp',hz,Or.inr h⟩
      filter_upwards [hb.continuousAt.eventually_ne h₁,hc.continuousAt.eventually_ne h₂]
        with v hv hv' _
      exact ⟨hv,hv'⟩
    · filter_upwards [ha.continuousAt.eventually_ne hz] with v hv hv'
      exact (hv hv').elim
  filter_upwards [hh] with g hg
  rintro ⟨p,hp,h₀,hbad⟩
  let t := ‖p‖⁻¹
  have hn := norm_pos_iff.mpr hp
  have ht : 0 < t := inv_pos.mpr hn
  have hs : t • p ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact inv_mul_cancel₀ hn.ne'
  obtain ⟨h₁,h₂,h₃⟩ := infinity_scale g p t
  obtain ⟨h₄,h₅⟩ := hg _ hs (by rw [h₁,h₀,mul_zero])
  rcases hbad with h | h
  · exact h₄ (by rw [h₂,h,smul_zero])
  · exact h₅ (by rw [h₃,h,mul_zero])

/-- The condition on the leading part is needed even if the field has
no affine zeros. Otherwise new ones might appear arbitrarily far away. -/
theorem good_finite_persists {f : Coeff} (hl : LeadingRegular f) (hf : ¬ badFinite f) :
    ∀ᶠ g in 𝓝 f, ¬ badFinite g := by
  obtain ⟨R,_,hR⟩ := Zeros.uniform_bound hl
  have hc : Continuous (fun v : Coeff × Plane => vel v.1 v.2) := by
    unfold vel hom; fun_prop
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ Metric.closedBall (0 : Plane) R,
      vel g p = 0 → det g p ≠ 0 ∧ (0 < det g p → tr g p ≠ 0) := by
    apply (isCompact_closedBall (0 : Plane) R).eventually_forall_of_forall_eventually
    intro p _
    by_cases hp : vel f p = 0
    · have hd : det f p ≠ 0 := fun h => hf ⟨p,hp,Or.inl h⟩
      rcases lt_or_gt_of_ne hd with h | h
      · filter_upwards [Zeros.det_continuous.continuousAt.eventually_lt continuousAt_const h]
          with v hv _
        exact ⟨hv.ne,fun ht => (not_lt.mpr hv.le ht).elim⟩
      · have ht : tr f p ≠ 0 := fun h' => hf ⟨p,hp,Or.inr ⟨h,h'⟩⟩
        filter_upwards [Zeros.det_continuous.continuousAt.eventually_ne hd,
          Zeros.tr_continuous.continuousAt.eventually_ne ht] with v hv hv' _
        exact ⟨hv,fun _ => hv'⟩
    · filter_upwards [hc.continuousAt.eventually_ne hp] with v hv hv'
      exact (hv hv').elim
  filter_upwards [hR,hh] with g hg hh'
  rintro ⟨p,hp,hbad⟩
  obtain ⟨h₁,h₂⟩ := hh' p (hg hp) hp
  exact hbad.elim h₁ fun h => h₂ h.1 h.2

theorem equilibrium_hyperbolicity_persists {f : Coeff}
    (hf : ¬ badFinite f) (hi : ¬ badInfinity f) :
    ∀ᶠ g in 𝓝 f, ¬ badFinite g ∧ ¬ badInfinity g :=
  (good_finite_persists (leading_of_good_infinity hi) hf).and (good_infinity_persists hi)

end Chambers

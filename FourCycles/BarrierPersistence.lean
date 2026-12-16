module

public import FourCycles.ReturnInterval
public import FourCycles.StarCycles

@[expose] public section

/-!
# Lower bounds stable under coefficient perturbations

The original ovals are used to locate *section crossings*. They need not
remain barriers for the perturbed field. This lets all twelve coefficients
vary, including the constant terms.
-/

namespace FourCycles.Barriers
open Set Filter Rotation
open scoped Topology
noncomputable section

private def rescale (c : Flow.Coeff) (s : ℝ) (hs : s ≠ 0) :
    Conjugacy (Flow.field (s • c)) (Flow.field c) where
  map := Homeomorph.refl Plane
  scale := s⁻¹
  nz := inv_ne_zero hs
  df := differentiable_id
  db := differentiable_id
  velocity z := by
    change (Flow.field c).eval z =
      s⁻¹ • fderiv ℝ id z ((Flow.field (s • c)).eval z)
    have he : (Flow.field (s • c)).eval z = s • (Flow.field c).eval z := by
      apply Prod.ext <;> simp [Flow.field,Field.eval,Poly.eval] <;> ring
    simp [he,hs]

namespace Data

private theorem coeff_scale (A : Data) (s : ℝ) :
    s • Flow.coefficients (A.field 1) = Flow.coefficients (A.field s) := by
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [Flow.coefficients,field] <;> ring

/-- A single pair of strict barriers gives a persistent cycle. Its only
positive ray crossing lies strictly between the two reference levels. -/
theorem persistent_band {A : Data} (hA : A.Good) {s lo hi : ℝ}
    (hs : s ≠ 0) (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ R/2)
    (hin : A.Outward s lo) (hout : A.Outward (-s) hi) :
    ∀ᶠ c in 𝓝 (Flow.coefficients (A.field 1)),
      ∃ Γ ∈ (Flow.field c).cycles, ∃ x ∈ Ioo 0 R, Γ ∩ ray = {(x,0)} ∧
        A.P x 0 ∈ Ioo (lo^2) (hi^2) := by
  obtain ⟨a,b,ha,hab,haxis,hsec,_⟩ := A.axis_section hA hl hlh hR
  have he : (A.field s).about 0 = A.field s := by
    simp [Field.about,offset,Poly.dx,Poly.dy,Poly.eval]
  have hp := persistent_cycle_of_section he (A.annulus_compact hA lo hi)
    (A.annulus_turns hA hs hl) (A.annulus_inward hA hl hlh hR hin hout)
    (A.field_zero s) ha hab hsec haxis
  have hc : Tendsto (fun c : Flow.Coeff => s • c)
      (𝓝 (Flow.coefficients (A.field 1))) (𝓝 (Flow.coefficients (A.field s))) := by
    rw [← A.coeff_scale s]
    exact (show Continuous (fun c : Flow.Coeff => s • c) by fun_prop).continuousAt
  have hb : b < R := by
    have hh := A.radius_lt hA (hl.trans hlh) hR (haxis b (right_mem_Icc.mpr hab.le))
    simpa only [A.radius_axis b (ha.trans hab).le] using hh
  have hm := A.ray_increasing 1 0 hA (by simp [I])
  simp only [mul_one,mul_zero] at hm
  filter_upwards [hc.eventually hp] with c h
  obtain ⟨Γ,hΓ,x,hx,hh⟩ := h
  have hr : markRay 0 = ray := by ext; simp [markRay_iff]
  rw [hr,launch,zero_add] at hh
  have hcy := (rescale c s hs).cycle hΓ
  change id '' Γ ∈ (Flow.field c).cycles at hcy
  rw [image_id] at hcy
  have hxR : x ∈ Ioo 0 R := ⟨ha.trans hx.1,hx.2.trans hb⟩
  have hx' := Ioo_subset_Icc_self hxR
  have h₁ := hm (show a ∈ Icc 0 R from ⟨ha.le,(hab.trans hb).le⟩) hx' hx.1
  have h₂ := hm hx' (show b ∈ Icc 0 R from ⟨(ha.trans hab).le,hb.le⟩) hx.2
  exact ⟨Γ,hcy,x,hxR,hh,((haxis a (left_mem_Icc.mpr hab.le)).2.1.trans_lt h₁),
    h₂.trans_le (haxis b (right_mem_Icc.mpr hab.le)).2.2⟩

/-- The same lower bound as `Data.lower_bound` persists on a neighborhood
in coefficient space. Recording the intersection leaves room to count a
second nest, even when the two equilibria move. -/
theorem persistent_lower_bound {A : Data} {h : ℕ} {s : ℝ}
    (hA : A.Good) (hs : s ≠ 0)
    (H : ∀ i ≤ h, A.Outward (s*(-1)^i) (level h i)) :
    ∀ᶠ c in 𝓝 (Flow.coefficients (A.field 1)),
      (h : ℕ∞) ≤ {Γ ∈ (Flow.field c).cycles |
        ∃ x ∈ Ioo 0 R, Γ ∩ ray = {(x,0)}}.encard := by
  have each (i : Fin h) : ∀ᶠ c in 𝓝 (Flow.coefficients (A.field 1)),
      ∃ Γ ∈ (Flow.field c).cycles, ∃ x ∈ Ioo 0 R, Γ ∩ ray = {(x,0)} ∧
        A.P x 0 ∈ Ioo ((level h i)^2) ((level h (i+1))^2) := by
    have ho := H (i.val+1) i.isLt
    rw [pow_succ,mul_neg_one,mul_neg] at ho
    exact persistent_band hA (mul_ne_zero hs (pow_ne_zero _ (by norm_num)))
      (level_pos h i) (level_order i.isLt) (level_bound i.isLt) (H i i.isLt.le) ho
  filter_upwards [eventually_all.mpr each] with c hc
  choose f hf x hx hcross hlevel using hc
  have hd (i j : Fin h) (hij : i < j) : f i ≠ f j := by
    intro he
    have he' := hcross i
    rw [he,hcross j,singleton_eq_singleton_iff] at he'
    have hlow := (hlevel j).1
    rw [show x j = x i from congrArg Prod.fst he'] at hlow
    have hle := level_mono h (show i.val+1 ≤ j.val from hij)
    exact (hlow.trans (hlevel i).2).not_ge (pow_le_pow_left₀ (level_pos h (i+1)).le hle 2)
  have hi : Function.Injective f := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => hd j i h he.symm)
      (le_of_not_gt fun h => hd i j h he)
  have sub : range f ⊆ {Γ ∈ (Flow.field c).cycles |
      ∃ x ∈ Ioo 0 R, Γ ∩ ray = {(x,0)}} :=
    range_subset_iff.mpr fun i => ⟨hf i,x i,hx i,hcross i⟩
  simpa using hi.encard_range.symm.le.trans (encard_le_encard sub)

end Data
end
end FourCycles.Barriers

import DuplexJets261

/-! The local geometry of the intercept graph. At a cubic
contact its radial derivative decreases then increases.
We only need the mean value theorem for this geometry. -/
open Set
noncomputable section
namespace Chambers.Fence.Two.Crest
variable {f g h : ℝ → ℝ} {L R x y z A : ℝ}

theorem mean (H : ∀ u∈Icc L R,HasDerivAt f (g u) u) (hx : L≤x) (hy : y≤R) (hxy : x<y) :
    ∃u∈Ioo x y, f y-f x=(y-x)*g u := by
  have hv (u : ℝ) (hu : u∈Icc x y) := H u ⟨hx.trans hu.1,hu.2.trans hy⟩
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g hxy (fun u hu => (hv u hu).continuousAt.continuousWithinAt)
    (fun u hu => hv u (Ioo_subset_Icc_self hu))
  exact ⟨u,hu,by rw [he,mul_div_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]⟩

structure Draw (f g h : ℝ → ℝ) (L R : ℝ) : Prop where
  first : ∀ u∈Icc L R,HasDerivAt f (g u) u
  second : ∀ u∈Icc L R,HasDerivAt g (h u) u

theorem Draw.right (H : Draw f g h L R) (hx : L≤x) (hy : y≤R) (he : g x=0) (hxy : x<y) :
    ((∀u∈Ioo x y,0<h u) → f x<f y ∧ f y-(y-x)*g y<f x) ∧
    ((∀u∈Ioo x y,h u<0) → f y<f x) := by
  obtain ⟨u,hu,h₁⟩ := mean H.first hx hy hxy
  obtain ⟨v,hv,h₂⟩ := mean H.second hx (hu.2.le.trans hy) hu.1
  obtain ⟨w,hw,h₃⟩ := mean H.second (hx.trans hu.1.le) hy hu.2
  constructor
  · intro ha
    have hg := mul_pos (sub_pos.mpr hu.1) (ha v ⟨hv.1,hv.2.trans hu.2⟩)
    have hh := mul_pos (sub_pos.mpr hu.2) (ha w ⟨hu.1.trans hw.1,hw.2⟩)
    have hk := mul_pos (sub_pos.mpr hxy) (show 0<g u by linarith only [he,h₂,hg])
    have hl := mul_pos (sub_pos.mpr hxy) (show 0<g y-g u by linarith only [hh,h₃])
    constructor <;> linarith only [hk,hl,h₁]
  intro ha
  have hg := mul_neg_of_pos_of_neg (sub_pos.mpr hu.1) (ha v ⟨hv.1,hv.2.trans hu.2⟩)
  linarith only [h₁,mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (show g u<0 by linarith only [he,h₂,hg])]

theorem Draw.left (H : Draw f g h L R) (hx : x≤R) (hy : L≤y) (he : g x=0) (hyx : y<x) :
    ((∀u∈Ioo y x,0<h u) → f y-(y-x)*g y<f x) ∧
    ((∀u∈Ioo y x,h u<0) → f y<f x) := by
  obtain ⟨u,hu,h₁⟩ := mean H.first hy hx hyx
  constructor
  · intro ha
    obtain ⟨v,hv,h₂⟩ := mean H.second hy (hu.2.le.trans hx) hu.1
    have hg := mul_pos (sub_pos.mpr hu.1) (ha v ⟨hv.1,hv.2.trans hu.2⟩)
    linarith only [h₁,mul_pos (sub_pos.mpr hyx) (show 0<g u-g y by linarith only [h₂,hg])]
  intro ha
  obtain ⟨w,hw,h₃⟩ := mean H.second (hy.trans hu.1.le) hx hu.2
  have hh := mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) (ha w ⟨hu.1.trans hw.1,hw.2⟩)
  linarith only [h₁,mul_pos (sub_pos.mpr hyx) (show 0<g u by linarith only [he,hh,h₃])]

def Trend (h : ℝ → ℝ) (L R : ℝ) (cubic : Prop) :=
  (∀u∈Icc L R,0<h u) ∨ (∀u∈Icc L R,h u<0) ∨ (cubic ∧ StrictMonoOn h (Icc L R))

theorem Draw.edge (H : Draw f g h L R) (hx : x∈Ioo L R) (he : g x=0) (ht : Trend h L R (h x=0)) :
    (∀ y∈Icc L R, y≠x → f y<f x ∨ f y-(y-x)*g y<f x) ∧
      (h x=0 → f L<f x ∧ f x<f R) := by
  have ha := Ioo_subset_Icc_self hx
  have hu {y : ℝ} (hy : y∈Icc L R) (hh : y<x) := H.left ha.2 hy.1 he hh
  have hv {y : ℝ} (hy : y∈Icc L R) (hh : x<y) := H.right ha.1 hy.2 he hh
  rcases ht with ht|ht|⟨hj,ht⟩
  · refine ⟨fun y hy he' => .inr ?_,fun hh => ((ht x ha).ne' hh).elim⟩
    rcases lt_or_gt_of_ne he' with hh|hh
    · exact (hu hy hh).1 (fun u hk => ht _ ⟨hy.1.trans hk.1.le,hk.2.le.trans ha.2⟩)
    exact ((hv hy hh).1 (fun u hk => ht _ ⟨ha.1.trans hk.1.le,hk.2.le.trans hy.2⟩)).2
  · refine ⟨fun y hy he' => .inl ?_,fun hh => ((ht x ha).ne hh).elim⟩
    rcases lt_or_gt_of_ne he' with hh|hh
    · exact (hu hy hh).2 (fun u hk => ht _ ⟨hy.1.trans hk.1.le,hk.2.le.trans ha.2⟩)
    exact (hv hy hh).2 (fun u hk => ht _ ⟨ha.1.trans hk.1.le,hk.2.le.trans hy.2⟩)
  have hl {y : ℝ} (hy : y∈Icc L R) (hh : y<x) := (hu hy hh).2
    (fun u hk => (ht ⟨hy.1.trans hk.1.le,hk.2.le.trans ha.2⟩ ha hk.2).trans_eq hj)
  have hr {y : ℝ} (hy : y∈Icc L R) (hh : x<y) := (hv hy hh).1
    (fun u hk => hj.symm.trans_lt (ht ha ⟨ha.1.trans hk.1.le,hk.2.le.trans hy.2⟩ hk.1))
  have hlr := ha.1.trans ha.2
  refine ⟨fun y hy hh => ?_,fun _ => ⟨hl (left_mem_Icc.mpr hlr) hx.1,(hr (right_mem_Icc.mpr hlr) hx.2).1⟩⟩
  exact (lt_or_gt_of_ne hh).imp (hl hy) (fun hi => (hr hy hi).2)
end Chambers.Fence.Two.Crest
import KeelCusp261

/-! At a cubic merger choose the pressure
    sign by the curvature of the surviving
    simple radius. On that side the slope
    dominates the displacement. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
namespace Cusp
variable {l r ε:ℝ}
theorem span {G:Node→ℝ} (h:∀ s∈Ioo l r,AnalyticAt ℝ G (s,v))
    (hx:x∈Ioo l r) (hy:y∈Ioo l r) (hxy:x<y):∃ t∈Ioo x y, G (y,v)-G (x,v)=(y-x)*R G (t,v):=by
  have hu(t:ℝ)(ht:t∈Icc x y):=R_deriv (h t ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩)
  obtain ⟨t,ht,he⟩:=exists_hasDerivAt_eq_slope (fun z=>G (z,v)) (fun z=>R G (z,v)) hxy
    (fun t ht=>(hu _ ht).continuousAt.continuousWithinAt) (fun t ht=>hu _ (Ioo_subset_Icc_self ht))
  refine ⟨t,ht,?_⟩
  linarith only [(eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he]

namespace Conv
variable (h:Conv a v l r)
include h
theorem inc:StrictMonoOn (fun z=>bend a (z,v)) (Ioo l r):=by
  intro x hx y hy hh
  obtain ⟨t,ht,he⟩:=span (G:=bend a) (fun _ ht=>R_reg (R_reg (h _ ht).1)) hx hy hh
  exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hh) (h t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩).2.2)

theorem slopes (hx:x∈Ioo l r) (hy:y∈Ioo l r) (hh:x<y):
    (0≤bend a (x,v) → dr a (x,v)≤dr a (y,v)) ∧ (bend a (y,v)≤0 → dr a (y,v)≤dr a (x,v)):=by
  obtain ⟨t,ht,he⟩:=span (G:=dr a) (fun _ ht=>R_reg (h _ ht).1) hx hy hh
  have hu:t∈Ioo l r:=⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
  constructor
  · intro hz
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hh.le) (hz.trans (h.inc hx hu ht.1).le))
  intro hz
  exact sub_nonpos.mp (he.symm ▸ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh.le) ((h.inc hu hy ht.2).le.trans hz))

theorem bound (hx:x∈Ioo l r) (hy:y∈Ioo l r) (hh:x<y) (hm:r-l<ε) (hi:D a (x,v)<D a (y,v)):
    (0≤bend a (x,v) → D a (y,v)-D a (x,v)≤ε*dr a (y,v)) ∧
    (bend a (y,v)≤0 → D a (y,v)-D a (x,v)≤ε*dr a (x,v)):=by
  obtain ⟨t,ht,he⟩:=span (fun _ ht=>(h _ ht).1) hx hy hh
  change D a (y,v)-D a (x,v)=(y-x)*dr a (t,v) at he
  have hu:t∈Ioo l r:=⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
  have hp:0≤dr a (t,v):=(pos_of_mul_pos_right (he ▸ sub_pos.mpr hi) (sub_nonneg.mpr hh.le)).le
  have hl:y-x≤ε:=by linarith only [hx.1,hy.2,hm]
  have hb:0≤ε:=(sub_nonneg.mpr hh.le).trans hl
  refine ⟨fun hv=>he.trans_le (mul_le_mul hl ?_ hp hb),fun hv=>he.trans_le (mul_le_mul hl ?_ hp hb)⟩
  · exact (h.slopes hu hy ht.2).1 (hv.trans (h.inc hx hu ht.1).le)
  exact (h.slopes hx hu ht.1).2 ((h.inc hu hy ht.2).le.trans hv)

theorem brace (hx:x∈Ioo l r) (hy:y∈Ioo l r) (hs:Solo a v x) (hz:0<y) (hm:r-l<ε)
    {σ:ℝ} (hσ:σ=1 ∨ σ= -1) (hv:0≤σ*bend a (x,v)) (he:0<σ*D a (y,v)):σ*D a (y,v)≤ε*dr a (y,v):=by
  rcases hσ with rfl|rfl
  · rw [one_mul] at he hv ⊢
    have ht:=Solo.before hs hz he
    simpa only [hs.zero,sub_zero] using (h.bound hx hy ht hm (hs.zero.trans_lt he)).1 hv
  rw [neg_one_mul,neg_nonneg] at hv
  rw [neg_one_mul,neg_pos] at he
  have ht:y<x:=by
    rcases lt_trichotomy y x with hh|rfl|hh
    · exact hh
    · exact (he.ne hs.zero).elim
    exact (he.not_gt (hs.right hh (fun _ ht=>(h _ ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩).2.1))).elim
  simpa only [neg_one_mul,hs.zero,zero_sub] using (h.bound hy hx ht hm (he.trans_eq hs.zero.symm)).2 hv
end Conv
end Cusp
end Chambers.Sct.Jump.Shoal.Keel
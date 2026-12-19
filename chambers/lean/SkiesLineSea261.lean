import SkiesLineFitChart261

/-! The sheet with negative test and a single source
orbit meets the mixed eastern sheet. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
def Branch (r s : ℝ) (w : Data) := Hub 1 w ∧ 0<r*test w ∧ 0<s*tr w.f w.q
def Arrivals (r s : ℝ) := ∀w,Branch r s w→Landing w
variable {r s : ℝ} {b : Data}
theorem Arrivals.of_one (h : Bridges (Branch r s)) (hb : Branch r s b) (he : Landing b) : Arrivals r s :=
  fun w hw=>he.prepend (.from_join (h w b hw hb))
theorem anchoring (hb : b.Roots) (hd : b.d<0) (hk : b.f∈U) (hs : sizes b.f b.r=(1,1)) : Anchor b := by
  have hc := occupied_iff.mpr (show (sizes b.f b.r).2≠0 by rw [hs];exact one_ne_zero)
  refine ⟨hb,hk,Binest.occ_present hc,?_,hd⟩
  intro hv
  have hn := trace_ne_zero hk _ hb.marked.1.1 hb.marked.1.2
  obtain ⟨G,hG,hm⟩ := hv.resolve_left (by rw [field_trace];exact hn)
  exact hb.pr (unique_of_equal (show equalCounts (sizes b.f b.r) by rw [hs];rfl)
    ⟨G,(hb.signed_west.member ((field_eval _ _).trans hb.zn.1) hG hm).1⟩)
namespace LineBridge
variable {e:ℝ}
theorem shore (h : e∈rangeOf) (hk : post.Call (-e) e) : Anchor (far e) ∧ Access (post.ramp (-e) e) (far e).f := by
  have hb := far_roots h
  have hh : Pushes (matrix (-e)) 0 (far e).f (post.ramp (-e) e) := (far_spec h) ▸ hb.scale (neg_ne_zero.mpr h.1.ne')
  have hc : act (matrix (-e)) (far e).r + 0=Model.seat (-e) := by
    rw [Data.mark]
    simp [matrix,Model.seat,act,far,fit,neg_div,h.1.ne']
  have hv := hh.sizes_eq (far e).r
  rw [hc,hk.2] at hv
  have ht : (far e).d<0 := by
    unfold far fit Model.mix Model.sl Model.w post
    nlinarith only [h.1,h.2,mul_lt_mul_of_pos_left h.2 h.1]
  exact ⟨anchoring hb ht (hh.regular.mp hk.1) hv,Access.frame hh hk.1⟩
theorem rises : ∀ᶠ e in 𝓝[>] (0:ℝ),Branch (-1) 1 (near e) ∧ Landing (near e) := by
  have h : ∀ᶠ e in 𝓝[>] (0:ℝ),e∈rangeOf := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [h,post.crossing (.inl rfl) (s:=1) (by norm_num [Model.b,post])] with e h hs
  rw [one_mul] at hs
  obtain ⟨hb,ha,ht⟩ := arrive (near_roots h) rfl h.1.ne' (near_spec h) hs.1
  obtain ⟨hc,hd⟩ := shore h hs.2.1
  have hu : test (near e)<0 := by unfold test near fit;linarith only [h.2]
  exact ⟨⟨hb,by simpa using hu,by rw [ht,one_mul];exact h.1⟩,
    _,hc,ha.symm.trans ((Access.from_join hs.2.2).trans hd)⟩
theorem single_shore (he : Bridges (Branch (-1) 1)) : Arrivals (-1) 1 := by
  obtain ⟨e,hg,hv⟩ := rises.exists
  exact Arrivals.of_one he hg hv
end LineBridge
end Chambers.Skies.Median
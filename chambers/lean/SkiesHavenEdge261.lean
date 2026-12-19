import SkiesHavenSector261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Gust
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {d u t:ℝ} {f:Coeff}

open FourCycles.Focus.General
open FourCycles (launch markRay rayReturn)
theorem negative_edge (h:w.Roots) (ht:Weak w) (he:ell w<0) (hu:0<u):
    ∃t∈Ioo 0 u,FourCycles.Confinement.delta (field w.f) w.q t<0:=by
  obtain ⟨v,hv,hg⟩:=first_mul h ht
  have hp:Hopf.first w.f w.q<0:=hg.symm ▸ mul_neg_of_pos_of_neg hv he
  have hn:D4 (mode (field w.f) w.q)<0:=neg_of_mul_neg_right hp (by norm_num)
  have hr:=Hopf.zeroTrace ht h.marked.2.1.2
  let P:=order hr (F4 _) hn.ne
  have hv:P.c<0:=mul_neg_of_pos_of_neg (div_pos hr.wpos (pow_pos hr.wpos _)) hn
  obtain ⟨r,hh,hs⟩:=Hopf.stable_test P hr (mul_pos_of_neg_of_neg hv neg_one_lt_zero) hu
  have hi:=hs.self_of_nhds h.zn.2.1
  rw [mul_neg_one,neg_pos] at hi
  exact ⟨r,hh,hi⟩
open FourCycles Confinement Restoration One.Stable
theorem expanding_edge (h:w.Roots) (ht:Weak w) (he:ell w<0) (hw:Wake w):
    ∃r∈Ascend.hits (field w.f) w.q,0≤deriv (Confinement.delta (field w.f) w.q) r:=by
  obtain ⟨G,hG⟩:=hw
  obtain ⟨y,_,hy,hr⟩:=launches hG.orbit hG.around
  have hz: (field w.f).eval w.q=0:=(field_eval _ _).trans hG.zero
  have hf:=periodic_fixed hG.orbit hG.around hz (horiz h) hy (hr true)
  have hd:=disk_return hG.orbit hG.around hz (horiz h) hy (hr true)
  obtain ⟨b,hb,hv⟩:=negative_edge h ht he hy
  have hi (r:ℝ) (hh:r∈Icc b (y true)):=hd r ⟨hb.1.trans_le hh.1,hh.2⟩
  obtain ⟨r,hq,he,hj⟩:=find_cross true (f:=Confinement.delta (field w.f) w.q) hb.2
    (fun r hr=>((hi r hr).regular hz).1.sub analyticAt_id) ⟨hv.le,(sub_eq_zero.mpr hf).ge⟩
  exact ⟨r,⟨hi r hq,he⟩,hj⟩
theorem not_strict (h:w.Roots) (ht:Weak w) (he:ell w<0) (hw:Wake w):¬Fence.Strict (field w.f) w.q:=by
  intro hf
  obtain ⟨r,hr,h₁⟩:=expanding_edge h ht he hw
  have hz: (field w.f).eval w.q=0:=(field_eval _ _).trans h.zn.2.1
  obtain ⟨G,hg,hu⟩:=hr.1.orbit hz (sub_eq_zero.mp hr.2)
  have hv:=periodic_inside hu.periodic (show w.q∈(field w.f).good from
    ⟨hz,by rw [field_trace,field_det];exact weak_turn h ht⟩) (horiz h)
    (hg.symm ▸ mem_singleton _ : launch w.q r∈G∩markRay w.q).1
  have hp:=hf _ hv _ _ hu
  have he:=(((hr.1.regular hz).1.differentiableAt).hasDerivAt.sub (hasDerivAt_id' r)).deriv
  exact (he.trans_lt (sub_neg.mpr hp)).not_ge h₁
end Chambers.Skies.Median.Coast.Gust
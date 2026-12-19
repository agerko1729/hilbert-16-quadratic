import LagoonCurrent261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
theorem less_right {v:ℝ→ℝ} {l:ℝ} (hv:HasDerivAt v l 0) (h:l<0):∀ᶠ t in 𝓝[>] (0:ℝ),v t<v 0:=by
  filter_upwards [self_mem_nhdsWithin,hv.tendsto_slope_zero_right.eventually (eventually_lt_nhds h)] with s hs he
  simp only [zero_add,smul_eq_mul] at he
  exact sub_neg.mp (neg_of_mul_neg_right he (inv_pos.mpr hs).le)
theorem less_left {v:ℝ→ℝ} {l:ℝ} (hv:HasDerivAt v l 0) (h:0<l):∀ᶠ t in 𝓝[<] (0:ℝ),v t<v 0:=by
  filter_upwards [self_mem_nhdsWithin,hv.tendsto_slope_zero_left.eventually (eventually_gt_nhds h)] with s hs he
  simp only [zero_add,smul_eq_mul] at he
  exact sub_neg.mp (neg_of_mul_pos_right he (by rw [←one_div];exact div_nonpos_of_nonneg_of_nonpos zero_le_one (le_of_lt hs)))
namespace Sec
variable {c:Sec} {i w:ℝ}
theorem Roots.sum (he:c.Roots i w) (h:c.Live):c.T*c.r=(1+c.q)*(1+c.r)-c.q*(i+w):=by
  apply mul_left_cancel₀ h.na
  rw [←mul_assoc,←trace];exact he.2
theorem Roots.lower (he:c.Roots i w) (h:c.Live) (hq:0<c.q) (hw:1<w) (hi:1 < i) (hd:0≤c.d):
    c.sp<0 ∧ 0<c.jp:=by
  have hp:0<c.P:=by unfold P;linarith only [hq]
  have hr:=h.1
  have hz:0<1-c.r:=he.1 ▸ mul_pos (mul_pos (mul_pos hq (sq_pos_of_ne_zero h.na)) (sub_pos.mpr hi)) (sub_pos.mpr hw)
  have ha:0<c.α:=div_pos hz h.2.2
  have hg:=h.gait hp hd
  have hb:c.rp<0:=div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hr)) ha) hg) (by positivity)
  have hx:c.z'<0:=div_neg_of_neg_of_pos (by norm_num) (mul_pos hp (div_pos hz hr))
  have ht:c.P+c.r*(1+c.q-c.T)=c.q*(1+i+w):=by unfold P;linarith only [he.sum h]
  have hs:c.sp= -c.r*c.speed*(c.P+c.α^2*(c.P+c.r*(1+c.q-c.T)))/(c.q*c.α*c.P*(1+c.α^2)):=by
    unfold sp rp;field_simp;ring
  constructor
  · rw [hs,ht]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hg) (by positivity)) (by positivity)
  unfold jp
  have hk:=div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hx) hz) ha
  exact div_pos (by linarith only [hk,hb]) (by positivity)
theorem Roots.ceiling (he:c.Roots w w) (h:c.Live) (hq:0<c.q) (hw:1<w) (hd:0≤c.d):
    ∀ᶠ t in 𝓝[>] (0:ℝ),c.gapAt t<0:=by
  have hp:0<c.P:=by unfold P;linarith only [hq]
  obtain ⟨hs,hj⟩:=he.lower h hq hw hw hd
  obtain ⟨hu,hv⟩:=Roots.take h hp.ne' he h c.self c.z0 hq.ne'
  have hh:c.gapAt 0=0:=by rw [gapAt,hu,hv];ring
  have hb:HasDerivAt c.gapAt (4*((w-1)*c.sp-c.jp)) 0:=by
    refine ((((h.ds hp.ne').sub_const 2).fun_pow 2).fun_sub ((h.dj hp.ne' hq.ne').const_mul 4)).congr_deriv ?_
    rw [hu];ring
  exact (less_right hb (by linarith only [hj,mul_neg_of_pos_of_neg (sub_pos.mpr hw) hs])).mono fun _ ht=>ht.trans_eq hh
set_option maxHeartbeats 1800000 in
theorem Roots.zero_speed (he:c.Roots 0 w) (h:c.Live) (hq:0<c.q) (hw:1<w) (hr:1<c.r):
    (c.sp+c.jp)*c.α=2*c.r*(c.q*(w-c.r)+1+c.q+w)/(c.P^2*(c.r-1)):=by
  have hp:0<c.P:=by unfold P;linarith only [hq]
  have ht:c.T=((1+c.q)*(1+c.r)-c.q*w)/c.r:=(eq_div_iff h.1.ne').mpr (by simpa only [zero_add] using he.sum h)
  have ha:c.α^2=(c.r-1)/(c.q*(w-1)):=(eq_div_iff (mul_pos hq (sub_pos.mpr hw)).ne').mpr (by linarith only [he.1])
  have h₁:0<c.r-1:=sub_pos.mpr hr
  have h₂:0<w-1:=sub_pos.mpr hw
  have h₃:1-c.r≠0:=sub_ne_zero.mpr h.2.1.symm
  have hv:(c.sp+c.jp)*c.α=(-c.r*c.speed-c.r^2*c.α^2*c.speed*(1+c.q-c.T)/(c.P*(1+c.α^2))+
      c.r^2*c.speed/(c.P*(1+c.α^2))+2*c.r/(c.P*c.α^2))/c.q:=by
    unfold sp jp rp z' m;field_simp [h.na,h.1.ne'];ring
  rw [hv,ha,speed,ht]
  unfold z' m
  field_simp [h.1.ne']
  unfold P;ring
theorem Roots.floor (he:c.Roots 0 w) (h:c.Live) (hq:0<c.q) (hw:1<w) (hrw:c.r≤w):
    ∀ᶠ t in 𝓝[>] (0:ℝ),c.sumAt t+c.prodAt t<1:=by
  have hp:0<c.P:=by unfold P;linarith only [hq]
  have hr:1<c.r:=by
    linarith only [he.1,mul_pos (mul_pos hq (sq_pos_of_ne_zero h.na)) (sub_pos.mpr hw)]
  have ha:c.α<0:=div_neg_of_neg_of_pos (sub_neg.mpr hr) h.2.2
  have h₁:=sub_nonneg.mpr hrw
  have h₂:=sub_pos.mpr hr
  have hs:c.sp+c.jp<0:=by
    apply neg_of_mul_pos_left _ ha.le
    rw [he.zero_speed h hq hw hr];positivity
  obtain ⟨hu,hv⟩:=Roots.take h hp.ne' he h c.self c.z0 hq.ne'
  have hh:c.sumAt 0+c.prodAt 0=1:=by rw [hu,hv];ring
  exact (less_right ((h.ds hp.ne').fun_add (h.dj hp.ne' hq.ne')) hs).mono fun _ hk=>hk.trans_eq hh
end Sec
end Lagoon
end Chambers.Sct.Inlet

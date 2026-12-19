import InletFirst261

/-! Lowering the leading ratio preserves the negative first
    coefficient of a weak split mark. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
def changeQ (a:Sheet) (t:ℝ):Sheet:=((t,a.u),a.2)
structure Heart (a:Sheet):Prop where
  valid:a.Valid
  split:a.Split
  cold:a.sign<0
def Stair (a:Sheet):=a.u<a.v ∧ a.Split
theorem Stair.valid (h:a.Stair) (ht:a.q∈Ioo 0 1):a.Valid:=by
  obtain ⟨hu,hv,hw,hk⟩:=h
  have hx:=hu.trans hv
  refine ⟨ht,hu,hv.trans hw,?_,?_⟩
  · exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ht.1 hx) hv) hw
  exact mul_pos (mul_pos (mul_pos ht.1 (sub_pos.mpr (hx.trans one_pos))) (sub_pos.mpr (hv.trans one_pos))) (sub_pos.mpr hk)
theorem Stair.b (h:a.Stair) (hq:0≤a.q):0<a.B:=by
  unfold B
  have he:0<1-a.u-a.v-a.w:=by linarith only [h.1,h.2.1,h.2.2.2]
  linarith only [mul_nonneg hq he.le]
theorem Stair.sum (h:a.Stair):0<a.V:=by
  have ho:=h.2
  have h₁:=one_div_pos.mpr (sub_pos.mpr ((h.1.trans ho.1).trans one_pos))
  have h₂:=one_div_pos.mpr (sub_pos.mpr (ho.1.trans one_pos))
  have h₃:1<1/(1-a.w):=(lt_div_iff₀ (sub_pos.mpr ho.2.2)).mpr (by linarith only [ho.2.1])
  unfold V;linarith only [h₁,h₂,h₃]
theorem Stair.neg (h:a.Stair) (hv:a.Valid) (hs:a.sign≤0):1+a.u+a.v+a.w<0:=by
  by_contra! he
  have hz (x:ℝ) (hx:x<1):(3+x)/4≤1/(1-x):=by
    rw [le_div_iff₀ (sub_pos.mpr hx)]
    linarith only [sq_nonneg (1+x)]
  have hw:1<1/(1-a.w):=(lt_div_iff₀ (sub_pos.mpr h.2.2.2)).mpr (by linarith only [h.2.2.1])
  have ht:1≤a.V+a.q:=by
    unfold V
    linarith only [hz _ ((h.1.trans h.2.1).trans one_pos),hz _ (h.2.1.trans one_pos),he,h.2.2.2,hw,hv.1.1]
  unfold sign Z at hs
  have hb:=h.b hv.1.1.le
  linarith only [hs,hb,mul_le_mul_of_nonneg_left ht (add_pos hv.leading hb).le]
theorem Stair.lower (h:a.Stair) (hv:a.Valid) (hs:a.sign≤0) (ht:0≤t) (hi:t<a.q):
    (a.changeQ t).sign<0:=by
  let b:=a.changeQ t
  have hp:0<b.P:=by change 0<1+2*t;linarith only [ht]
  have hb:b.Stair:=h
  have hZ:0<b.Z:=add_pos hp (hb.b ht)
  have hg:a.P*b.Z≤b.P*a.Z:=by
    change (1+2*a.q)*((1+2*t)+(1+2*t-t*(1+a.u+a.v+a.w)))≤
      (1+2*t)*((1+2*a.q)+(1+2*a.q-a.q*(1+a.u+a.v+a.w)))
    linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hi) (h.neg hv hs)]
  apply neg_of_mul_neg_right _ hv.leading.le
  change a.P*(b.Z*(a.V+t)-b.P)<0
  change a.Z*(a.V+a.q)-a.P≤0 at hs
  linarith only [mul_lt_mul_of_pos_left hi (mul_pos hv.leading hZ),
    mul_le_mul_of_nonneg_right hg (add_pos h.sum hv.1.1).le,mul_nonpos_of_nonneg_of_nonpos hp.le hs]
theorem change_self (a:Sheet):a.changeQ a.q=a:=rfl
namespace Heart
variable (h:a.Heart)
include h
theorem stair:a.Stair:=⟨h.valid.2.1,h.split⟩
theorem supported:a.Supported:=h.valid.split_supported h.split (h.valid.attracts h.cold)
theorem zero:a.V<1/2:=by
  have he:=h.stair.lower h.valid h.cold.le le_rfl h.valid.1.1
  change ((1+2*0)+(1+2*0-0*(1+a.u+a.v+a.w)))*(a.V+0)-(1+2*0)<0 at he
  linarith only [he]
theorem lower (ht:0<t) (hi:t≤a.q):(a.changeQ t).Heart:=by
  rcases hi.eq_or_lt with rfl|hi
  · exact h
  exact ⟨(show (a.changeQ t).Stair from h.stair).valid ⟨ht,hi.trans h.valid.1.2⟩,h.split,
    h.stair.lower h.valid h.cold.le ht.le hi⟩
theorem goes (hf:a.Carries f) (ht:0<t) (hi:t≤a.q):(a.changeQ t).Carries f:=by
  have hc:Continuous a.changeQ:=by unfold changeQ;fun_prop
  apply hf.transfer (isPreconnected_Icc.image _ hc.continuousOn) _
    (mem_image_of_mem a.changeQ (right_mem_Icc.mpr hi)) (mem_image_of_mem a.changeQ (left_mem_Icc.mpr hi))
  rintro _ ⟨x,hx,rfl⟩;exact (h.lower (ht.trans_le hx.1) hx.2).supported
end Heart
end Sheet

end Chambers.Sct.Inlet

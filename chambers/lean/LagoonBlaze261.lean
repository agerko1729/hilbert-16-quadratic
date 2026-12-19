import LagoonOuter261
import InletBay261
import InletFlux261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def Blaze:=a.Inside ∧ a.u∈Ioo a.bar 1
def limitU:=2*(1+a.q)-a.q*(a.v+a.w)
def heatRoom:=1+1/(a.v-1)+1/(a.w-1)+a.P/a.limitU
def lowRoof:=1-1/(1/(1-a.bar)+a.heatRoom)
def lower:=a.place a.lowRoof
variable {a b:Sheet}
theorem Inner.index (hi:a.Inner) (hv:a.σ 0≤0):a.E≤0:=by
  rw [sigma] at hv
  unfold E gate
  rw [sub_nonpos,div_le_div_iff₀ (sub_pos.mpr hi.2.2) (sub_pos.mpr hi.2.1)]
  linarith only [hv]
theorem Inner.blaze (hi:a.Inner) (h:a.Valid) (hv:a.σ 0<0) (hs:0≤a.sign):a.Blaze:=by
  have hw:=hi.2.2.trans h.sorted.2.1
  have hZ:0<a.Z:=by
    by_contra! he
    have hu:=mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr he) (hi.index hv.le)
    have hk: -a.Z*(1/(a.w-1))<a.P:=by
      rw [mul_one_div,div_lt_iff₀ (sub_pos.mpr hw),Z]
      linarith only [a.highW h hi]
    rw [a.first_E hi hw] at hs
    linarith only [hs,hu,hk]
  have ht:0<a.Ux:=by
    have hk:a.V+a.q<1/(1-a.u):=by
      unfold V;linarith only [h.1.2,div_neg_of_pos_of_neg one_pos (sub_neg.mpr hi.2.2),div_neg_of_pos_of_neg one_pos (sub_neg.mpr hw)]
    have ht: a.P<a.Z/(1-a.u):=by
      rw [←mul_one_div];exact (sub_nonneg.mp hs).trans_lt (mul_lt_mul_of_pos_left hk hZ)
    rw [lt_div_iff₀ (sub_pos.mpr hi.2.1),a.relation] at ht
    linarith only [ht]
  have hh:a.Inside:=by
    refine ⟨h.1,hi.2.2,h.sorted.2.1,?_⟩
    unfold Ux at ht
    linarith only [ht,mul_pos (add_pos one_pos h.1.1) (sub_pos.mpr hi.2.1)]
  rw [hh.rate] at ht
  rw [hh.chord] at hv
  exact ⟨hh,max_lt (sub_pos.mp (pos_of_mul_pos_right ht hh.hn.le))
    (sub_neg.mp (neg_of_mul_neg_right hv hh.hR.le)),hi.2.1⟩
theorem Blaze.inner (h:a.Blaze):a.Inner:=⟨h.1.key.1.trans h.2.1,h.2.2,h.1.2.1⟩
theorem Blaze.valid (h:a.Blaze):a.Valid:=h.inner.valid h.1.1 h.1.2.2.1
theorem Inside.heatRoom_pos (h:a.Inside):0<a.heatRoom:=by
  have hn:0<a.limitU:=sub_pos.mpr h.2.2.2
  have hp:=h.hP
  have hu:=sub_pos.mpr h.2.1
  have hw:=sub_pos.mpr h.hw
  unfold heatRoom;positivity
theorem Inside.lower (h:a.Inside):a.lower.Blaze ∧ a.lower.Ember:=by
  have hd:0<a.limitU:=sub_pos.mpr h.2.2.2
  have hr:=sub_pos.mpr h.key.2
  have hp:=one_div_pos.mpr hr
  have hn:=add_pos hp h.heatRoom_pos
  let b:=a.lower
  have hk:b.Blaze:=by
    refine ⟨h.place _,?_,sub_lt_self _ (one_div_pos.mpr hn)⟩
    change a.bar<1-1/(1/(1-a.bar)+a.heatRoom)
    have hu:=one_div_lt_one_div_of_lt hp (lt_add_of_pos_right _ h.heatRoom_pos)
    rw [one_div_one_div] at hu
    linarith only [hu]
  refine ⟨hk,hk.valid,hk.inner.1,?_⟩
  have hh:a.limitU<b.Z:=by
    change b.limitU<b.Z
    unfold limitU Z P B
    linarith only [mul_pos hk.1.hq (sub_pos.mpr hk.2.2)]
  have hw:a.P/a.limitU<b.V+b.q:=by
    change a.P/a.limitU<1/(1-a.lowRoof)+1/(1-a.v)+1/(1-a.w)-1+a.q
    rw [lowRoof,sub_sub_cancel,one_div_one_div,heatRoom,show 1-a.v= -(a.v-1) by ring,show 1-a.w= -(a.w-1) by ring,div_neg,div_neg]
    linarith only [hp,h.hq]
  change 0<b.Z*(b.V+b.q)-a.P
  apply sub_pos.mpr
  have ht:=mul_lt_mul_of_pos_left hw hd
  rw [mul_div_cancel₀ _ hd.ne'] at ht
  exact ht.trans (mul_lt_mul_of_pos_right hh ((div_pos h.hP hd).trans hw))
end Sheet
end Chambers.Sct.Inlet

import InletRidge261
import InletDock261

/-! The weak lower-saddle parameter is an interval above
    the larger of two explicit thresholds. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def GT:=a.q*(a.v+a.w)/(1+a.q)-1
def GA:=(1+a.q-a.q*a.v)/(a.q+(1-a.q)*a.v)
def bar:=max a.GT a.GA
def Inside:=a.q∈Ioo 0 1 ∧ 1<a.v ∧ a.v<a.w ∧ a.q*(a.v+a.w)<2*(1+a.q)
def place (x:ℝ):Sheet:=((a.q,x),a.2)
def South:=a.Inside ∧ a.u∈Ioo a.bar 1 ∧ a.sign<0
def Ux:=(1+a.q)*(1+a.u)-a.q*(a.v+a.w)
theorem rateU:a.atTrace a.u 0=(1-a.u)*a.Ux:=by unfold atTrace B Ux;ring
theorem relation:a.Z=a.P*(1-a.u)+a.Ux:=by unfold Z P B Ux;ring
namespace Inside
variable {a} (h:a.Inside)
include h
theorem hq:0<a.q:=h.1.1
theorem hn:0<1+a.q:=add_pos one_pos h.hq
theorem hw:1<a.w:=h.2.1.trans h.2.2.1
theorem hP:0<a.P:=add_pos one_pos (mul_pos two_pos h.hq)
theorem hR:0<a.q+(1-a.q)*a.v:=add_pos h.hq (mul_pos (sub_pos.mpr h.1.2) (one_pos.trans h.2.1))
theorem hi:0<a.GA:=by
  apply div_pos _ h.hR
  linarith only [h.2.2.2,mul_lt_mul_of_pos_left h.2.2.1 h.hq]
theorem key:a.bar∈Ioo 0 1:=by
  have he:a.GT<1:=by unfold GT;rw [sub_lt_iff_lt_add,div_lt_iff₀ h.hn];linarith only [h.2.2.2]
  have hf:a.GA<1:=(div_lt_one h.hR).mpr (by linarith only [h.2.1])
  exact ⟨h.hi.trans_le (le_max_right ..),max_lt he hf⟩
theorem rate:a.Ux=(1+a.q)*(a.u-a.GT):=by unfold Ux GT;field_simp [h.hn.ne'];ring
theorem chord:a.σ 0=(a.q+(1-a.q)*a.v)*(a.GA-a.u):=by unfold GA σ B;rw [mul_sub,mul_div_cancel₀ _ h.hR.ne'];ring
theorem data (hx:a.u∈Ico a.bar 1):a.Inner∧0≤a.Ux∧a.σ 0≤0:=by
  refine ⟨⟨h.key.1.trans_le hx.1,hx.2,h.2.1⟩,?_,?_⟩
  · rw [h.rate];exact mul_nonneg h.hn.le (sub_nonneg.mpr ((le_max_left ..).trans hx.1))
  rw [h.chord];exact mul_nonpos_of_nonneg_of_nonpos h.hR.le (sub_nonpos.mpr ((le_max_right ..).trans hx.1))
theorem less (_hu:a.u<1):a.V+a.q<1/(1-a.u):=by
  unfold V
  linarith only [h.1.2,div_neg_of_pos_of_neg one_pos (sub_neg.mpr h.2.1),div_neg_of_pos_of_neg one_pos (sub_neg.mpr h.hw)]
theorem basin (he:a.u=a.bar):a.sign<0:=by
  have hx:a.u∈Ico a.bar 1:=⟨he.ge,he.trans_lt h.key.2⟩
  obtain ⟨hi,hu,hr⟩:=h.data hx
  have hp:=mul_pos h.hP (sub_pos.mpr hx.2)
  have hz:0<a.Z:=by rw [a.relation];exact add_pos_of_pos_of_nonneg hp hu
  rcases max_choice a.GT a.GA with hw|hw
  · have hr:a.Ux=0:=by rw [h.rate,he,bar,hw,sub_self,mul_zero]
    have ht:a.Z*(1/(1-a.u))=a.P:=by rw [a.relation,hr,add_zero];rw [mul_one_div,mul_div_cancel_right₀ _ (sub_pos.mpr hx.2).ne']
    exact sub_neg.mpr ((mul_lt_mul_of_pos_left (h.less hx.2) hz).trans_eq ht)
  have hs:a.σ 0=0:=by rw [h.chord,he,bar,hw,sub_self,mul_zero]
  have hk:a.Frame:=⟨h.1,hi,hs.ge⟩
  rw [a.first_E hi h.hw]
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos (neg_neg_of_pos hz)
    (add_pos_of_pos_of_nonneg (one_div_pos.mpr (sub_pos.mpr h.hw)) hk.index)).trans h.hP)
theorem place (s:ℝ):(a.place s).Inside:=h
theorem down (hx:a.bar≤x) (hy:x<a.u) (hu:a.u<1):(a.place x).sign<a.sign:=by
  let b:=a.place x
  have hp:=sub_pos.mpr hu
  have hq:=sub_pos.mpr (hy.trans hu)
  have he:0≤b.Ux:=((h.place x).data ⟨hx,hy.trans hu⟩).2.1
  have hw:0<a.P-a.q:=by unfold P;linarith only [h.hq]
  have hv:a.V-b.V=(a.u-x)/((1-a.u)*(1-x)):=by
    change 1/(1-a.u)+_+_-1-(1/(1-x)+1/(1-a.v)+1/(1-a.w)-1)=_
    field_simp;ring
  have hz:b.Z-a.Z=a.q*(a.u-x):=by unfold b Z P B Sheet.place;dsimp [q,u,v,w];ring
  have hd:a.sign-b.sign=(a.u-x)*(b.Z/((1-a.u)*(1-x))-a.q*(a.V+a.q)):=by
    change a.Z*(a.V+a.q)-a.P-(b.Z*(b.V+a.q)-a.P)=_
    linear_combination b.Z*hv-(a.V+a.q)*hz
  have hr:a.q/(1-a.u)<b.Z/((1-a.u)*(1-x)):=by
    apply (lt_div_iff₀ (mul_pos hp hq)).mpr
    rw [←mul_assoc,div_mul_cancel₀ _ hp.ne',b.relation]
    change a.q*(1-x)<a.P*(1-x)+b.Ux
    linarith only [he,mul_pos hw hq]
  have ha:a.q*(a.V+a.q)<a.q/(1-a.u):=by rw [←mul_one_div];exact mul_lt_mul_of_pos_left (h.less hu) h.hq
  apply sub_pos.mp
  rw [hd];exact mul_pos (sub_pos.mpr hy) (sub_pos.mpr (ha.trans hr))
end Inside
variable {a}
theorem South.seat (h:a.South):a.Seat 0:=by
  have ha:=(h.1.data ⟨h.2.1.1.le,h.2.1.2⟩).1
  refine ⟨ha.valid h.1.1 h.1.2.2.1,ha,le_rfl,?_⟩
  rw [h.1.chord];exact mul_neg_of_pos_of_neg h.1.hR (sub_neg.mpr ((le_max_right ..).trans_lt h.2.1.1))
theorem South.supported (h:a.South):Has (a,0):=by
  have ht:0<a.atTrace a.u 0:=by
    rw [a.rateU,h.1.rate]
    exact mul_pos (sub_pos.mpr h.2.1.2) (mul_pos h.1.hn (sub_pos.mpr ((le_max_left ..).trans_lt h.2.1.1)))
  exact ⟨h.seat,h.seat.weak ht.le h.2.2⟩
end Sheet
end Chambers.Sct.Inlet

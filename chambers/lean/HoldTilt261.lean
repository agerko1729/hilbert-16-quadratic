import HoldStop261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Stop
open Rich (mass ocean m u w L cap D Z margin root_cases locate pole eigenRoot scale)
open Glide (K)
variable {f:Coeff} {P:Base} {r:ℝ}
variable (h:Stop f P r) (he:cap P r=0)
include h he
theorem constants : P.a=r^2-P.d*r ∧ P.h=P.d-r*(1+P.b) := by
  have he:=he;unfold cap L at he
  have ht:=h.root;unfold Base.cubic at ht
  exact ⟨by linarith only [he],by linear_combination r*he+ht⟩
theorem weight : 0<mass P r:=by
  have hh:leadResultant P.W=w P r*mass P r:=by
    simp [leadResultant,Binary.resultant,Base.W,SecWeak.S,(h.constants he).1,(h.constants he).2,w,mass];ring
  exact pos_of_mul_pos_right (hh ▸ h.high) h.span.le
theorem companion : vel P.W (ocean P r)=0 := by
  have hk:=(h.weight he).ne'
  ext <;> simp [ocean,Base.W,SecWeak.S,vel,hom,(h.constants he).1,(h.constants he).2] <;> field_simp <;> unfold mass <;>ring
theorem shelf {p:Plane} (hz:vel P.W p=0) (hn:p.2≠0) : 1≤Z r p := by
  obtain ⟨j,hj,hk,rfl⟩:=locate hz hn
  have hv(z:ℝ)(hj:z^2=1) : 1≤Z r (pole P (eigenRoot P z)) := by
    have hu:=h.lower hj
    have ha:=he
    unfold cap at ha
    unfold margin at hu
    apply le_of_mul_le_mul_left _ (h.axis_pos)
    linarith only [ha,hu]
  rcases root_cases h.height h.two.le hj with e|e <;>rw [e] <;>exact hv _ (by norm_num)

theorem beyond : mass P r<1+r^2:=by
  have hh:=h.shelf he (h.companion he) (div_ne_zero (neg_ne_zero.mpr h.toShut.slope) (h.weight he).ne')
  have hy:Z r (ocean P r)=(1+r^2)/mass P r:=by unfold Z ocean;dsimp;ring
  rw [hy,le_div_iff₀ (h.weight he),one_mul] at hh
  refine lt_of_le_of_ne hh ?_
  intro e
  have ht:r^2*D P=(mass P r-(1+r^2))^2:=by
    unfold D mass;rw [(h.constants he).1,(h.constants he).2];ring
  rw [e,sub_self,zero_pow (by norm_num)] at ht
  exact (mul_pos (sq_pos_of_ne_zero h.toShut.slope) h.two).ne' ht
def point:Rich.Axis.Point where
  p:=w P r/(1+r^2)
  B:=Rich.pressure P r/(1+r^2)
  C:= -mass P r/(1+r^2)
  o:=1-(1+r^2)/mass P r
  hp:=div_pos h.span (by positivity)
  hb:=div_pos h.push (by positivity)
  hc:=div_neg_of_neg_of_pos (neg_neg_of_pos (h.weight he)) (by positivity)
  ho:=sub_neg.mpr ((one_lt_div (h.weight he)).mpr (h.beyond he))
def tilt (r:ℝ) (p:Plane):Plane:=(r*p.1+p.2,1-Z r p)
theorem law (p:Plane):vel (h.point he).f (tilt r p)=
    (r*(vel P.W p).1+(vel P.W p).2,-Z r (vel P.W p)):=by
  rw [Rich.Axis.Point.rate]
  have hk:1+r^2≠0:=by positivity
  have hm:mass P r≠0:=(h.weight he).ne'
  ext <;> simp [Rich.Axis.Point.law,point,tilt,Z,vel,hom,Base.W,SecWeak.S,
    Rich.pressure_eq, K,(h.constants he).1,(h.constants he).2]
  · field_simp;unfold mass w;ring
  ring
theorem outward {p:Plane} (hp:p∈sky P):0≤(tilt r p).2:=by
  obtain ⟨_,_,_,_,ht,hv⟩:=Cut.colors h.height
  have hh:(r-Cut.lo P)*(Cut.hi P-r)=0:=by unfold cap L at he;linear_combination r*ht-hv+he
  rcases mul_eq_zero.mp hh with hh|hh
  · change 0≤1-Z r p;rw [sub_eq_zero.mp hh];exact sub_nonneg.mpr (sky_angle hp).1
  change 0≤1-Z r p;rw [←sub_eq_zero.mp hh];exact sub_nonneg.mpr (sky_angle hp).2
theorem merit_strict : P.first<0:=by
  have hn:m P r≠0:=by intro e;have hp:=h.toShut.contrary h.height;rw [e,mul_zero] at hp;exact lt_irrefl _ hp
  have hv:=h.surplus
  unfold Rich.surplus at hv
  have ha:0<u P r:=lt_of_lt_of_le (sq_pos_of_ne_zero hn) (sub_nonneg.mp hv)
  rw [clock h.root,he,mul_zero,zero_sub];exact neg_neg_of_pos (mul_pos h.push ha)
end Chambers.Sct.Hold.Stop
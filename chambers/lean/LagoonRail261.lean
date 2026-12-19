import LagoonPier261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
def tilt (j s:ℝ):=(j+s)/(1-j*s)
def deck (a j s:ℝ):=(1+s^2)^2/(a*(1-j*s)^2)
def rail (a j s:ℝ):Bar:=((deck a j s,tilt j s),(s,s))
def drift (a j s:ℝ):=tilt j s+a*(j-s)*(1-j*s)/(1+s^2)
def rate (a j s:ℝ):=(1+j^2)/(1-j*s)^2*(1-(1-s^2)/deck a j s)
structure Span (u v t:ℝ):Prop where
  a:1<u
  j:0<v
  s:0≤t
  w:0<1-v*t
  room:deck u v t+t^2<1
  cord:u*v*t*(1-v*t)<1+t^2
variable {a j:ℝ}
theorem line (ha:a≠0) (hj:1-j*s≠0):(rail a j s).base=tag a j (drift a j s):=by
  have hv:1+s^2≠0:=by positivity
  simp only [base,rail,tag,A,B,hh,D,M,n,m,r,z,deck,drift,tilt]
  apply Prod.ext
  swap;· rfl
  apply Prod.ext <;>apply Prod.ext <;> dsimp only <;> field_simp <;>ring
theorem cord (ha:0<a) (hw:0<1-j*s):
    tilt j s*s<deck a j s+s^2 ↔ a*j*s*(1-j*s)<1+s^2:=by
  have hv:0<(1+s^2)/(a*(1-j*s)^2):=by positivity
  have he:deck a j s+s^2-tilt j s*s=(1+s^2-a*j*s*(1-j*s))*((1+s^2)/(a*(1-j*s)^2)):=by
    unfold deck tilt;field_simp [show 1-s*j≠0 by rw [mul_comm];exact hw.ne'];ring
  rw [←sub_pos,he,mul_pos_iff_of_pos_right hv,sub_pos]
theorem here {X:Bar} (h:X.Clearance) (hp:0≤X.m) (hm:X.m=X.n) (hd:0<X.D):
    ∃a j,Span a j X.m ∧ X=rail a j X.m:=by
  let a:=(1+X.z*X.m)^2/X.r
  let j:=(X.z-X.m)/(1+X.z*X.m)
  have hr:=h.r;have hz:=h.z
  have hw:0<1+X.z*X.m:=by positivity
  have hv:1<a:=by
    apply (one_lt_div hr).mpr
    nlinarith only [h.low,mul_nonneg hz.le hp,sq_nonneg (X.z*X.m)]
  have hh:X.M=X.m^2:=by unfold M;rw [←hm];ring
  have ht:0<j:=by
    apply div_pos _ hw
    rw [D,div_pos_iff_of_pos_right hr,hh,←hm] at hd
    linarith only [hd,mul_nonneg hz.le (sq_nonneg X.m),mul_lt_mul_of_pos_left h.low hz]
  have hi:1-j*X.m=(1+X.m^2)/(1+X.z*X.m):=by unfold j;field_simp;ring
  have hg:0<1-j*X.m:=by rw [hi];positivity
  have hk:tilt j X.m=X.z:=by unfold tilt;rw [hi];unfold j;field_simp;ring
  have hi':deck a j X.m=X.r:=by unfold deck;rw [hi];unfold a;field_simp
  refine ⟨a,j,⟨hv,ht,hp,hg,?_,?_⟩,?_⟩
  · rw [hi',←hh];linarith only [h.excess]
  · rw [←cord (zero_lt_one.trans hv) hg,hk,hi',←hh];exact h.chord
  unfold rail;rw [hi',hk];exact Prod.ext rfl (Prod.ext rfl hm.symm)
namespace Span
variable (h:Span a j s)
include h
theorem pos:0<a:=zero_lt_one.trans h.a
theorem floor:0<deck a j s:=by unfold deck;have ha:=h.pos;have hw:=h.w;positivity
theorem clear:(rail a j s).Clearance:=by
  have hh:=h.room
  refine ⟨h.floor,?_,div_pos (add_pos_of_pos_of_nonneg h.j h.s) h.w,?_,?_⟩
  · change deck a j s<1;nlinarith only [hh,sq_nonneg s]
  · change s*s<1-deck a j s;linarith only [hh]
  change tilt j s*s<deck a j s+s*s
  rw [←pow_two];exact (Bar.cord h.pos h.w).mpr h.cord
theorem form:(rail a j s).base=tag a j (drift a j s):=line h.pos.ne' h.w.ne'
theorem small:s^2+2*j*s<1:=by
  have hh:=((Bar.cord h.pos h.w).mpr h.cord).trans h.room
  rw [tilt,div_mul_eq_mul_div,div_lt_one h.w] at hh
  linarith only [hh]
theorem sub (ht:t∈Icc (0:ℝ) s):Span a j t:=by
  have hz:=ht.1;have hu:=ht.2;have ha:=h.pos;have hj:=h.j;have hs:=h.s;have hw:=h.w
  have hp:1-j*s≤1-j*t:=by gcongr
  have hh:=hw.trans_le hp
  have hf:deck a j t+t^2≤deck a j s+s^2:=by unfold deck;gcongr
  refine ⟨h.a,h.j,hz,hh,hf.trans_lt h.room,?_⟩
  have he:0≤1-s*t-j*(t+s):=by
    linarith only [h.small,mul_le_mul_of_nonneg_left hu hj.le,mul_le_mul_of_nonneg_left hu hs]
  have hm:t*(1-j*t)*(1+s^2)≤s*(1-j*s)*(1+t^2):=by linarith only [mul_nonneg (sub_nonneg.mpr hu) he]
  apply lt_of_mul_lt_mul_right _ (show 0≤1+s^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg ha.le hj.le),
    mul_lt_mul_of_pos_right h.cord (show 0<1+t^2 by positivity)]
theorem cut:j*length a j (drift a j s)<1+j^2:=by
  have he:1+j^2-j*length a j (drift a j s)=
      (1+j^2)*(1+s^2-a*j*s*(1-j*s))/((1+s^2)*(1-j*s)):=by
    unfold length drift tilt;field_simp [h.w.ne'];ring
  rw [←sub_pos,he];have hv:=sub_pos.mpr h.cord;have hw:=h.w;positivity
theorem smooth:DifferentiableAt ℝ (rail a j) s:=by
  have he:=h.w.ne';have hv:=mul_ne_zero h.pos.ne' (pow_ne_zero 2 he)
  unfold rail tilt deck;fun_prop
theorem falls:rate a j s<0:=by
  have hh:=h.w
  have he:1<(1-s^2)/deck a j s:=(one_lt_div h.floor).mpr (by linarith only [h.room])
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr he)
theorem flux:HasDerivAt (drift a j) (rate a j s) s:=by
  have h₁:=hasDerivAt_id' s
  have h₂:HasDerivAt (fun x:ℝ=>1-j*x) (-j) s:=by simpa using (h₁.const_mul j).const_sub 1
  have hh:=((h₁.const_add j).div h₂ h.w.ne').add
    ((((h₁.const_sub j).const_mul a).mul h₂).div ((h₁.pow 2).const_add 1) (show 1+s^2≠0 by positivity))
  convert hh using 1 <;>try rfl
  unfold rate deck
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp [h.pos.ne',h.w.ne'];ring
theorem lowering:StrictAntiOn (drift a j) (Icc 0 s):=by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t ht=>(h.sub ht).flux.continuousAt.continuousWithinAt)
  intro t ht
  have hh:=h.sub (interior_subset ht)
  rw [hh.flux.deriv];exact hh.falls
theorem range (hs:0<s):0<length a j (drift a j s):=by
  have hv:=h.lowering (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  rw [show drift a j 0=(1+a)*j by simp [drift,tilt];ring] at hv
  exact sub_pos.mpr hv
end Span
end Lagoon.Bar
end Chambers.Sct.Inlet

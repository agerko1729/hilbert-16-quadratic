import RichLink261
open Set
noncomputable section
namespace Chambers.Sct.Rich.Vessel
open Chambers.Affine Wheel Flank
variable {v:Well} (u:Vessel v)
def f:=u.k • (-v.F v.seed)
def map (p:Plane):=act u.A p+v.M
def r:= -u.A.2.2/u.A.1.2
def x:=u.A.1.1*u.r+u.A.2.1
theorem incline (h:v.Prime) : u.A.1.2<0 := by
  have e:=congrArg Prod.snd u.peg
  simp [act,Well.M,Well.pole] at e
  linarith only [e,inv_lt_one_of_one_lt₀ h.right]
theorem line (h:v.Prime) : act u.A (u.r,1)=(u.x,0) := by
  have he:=(u.incline h).ne
  simp [act,r,x];field_simp;ring
theorem offset (h:v.Prime) : u.x<0 := by
  have he:=u.mirror
  have hh:u.A.1.2*u.x= -determinant u.A:=by
    have hz:=(u.incline h).ne
    unfold x r determinant wedge;field_simp;ring
  exact neg_of_mul_pos_right (hh.symm ▸ neg_pos.mpr he) (u.incline h).le
theorem cubic_ang (P:Base) (s:ℝ):ang P.W (s,1)= -P.cubic s := by
  simp [ang,hom,Base.W,SecWeak.S,Base.cubic];ring
theorem root (h:v.Prime) : u.P.cubic u.r=0 := by
  have ht:=u.frame.angular (u.r,1)
  rw [u.line h,cubic_ang] at ht
  have he:ang u.f (u.x,0)=0:=by
    unfold f;rw [Well.F,v.terms h.unit];simp [ang,hom,Offset.Raw.make]
  exact neg_eq_zero.mp ((mul_eq_zero.mp (ht.symm.trans he)).resolve_left u.mirror.ne)
theorem width (h:v.Prime) : 0<w u.P u.r := by
  have he:=u.root h
  have ht: hom u.P.W (u.r,1) 0= -w u.P u.r • (u.r,1):=by
    unfold Base.cubic at he
    ext <;>simp [Base.W,SecWeak.S,hom,w]
    · linear_combination he
    ring
  have hv:=u.frame.boundary (u.r,1)
  rw [ht,act_scale,u.line h] at hv
  have hh:=congrArg Prod.fst hv
  rw [Well.F,v.terms h.unit] at hh
  simp [hom,Offset.Raw.make] at hh
  have hu:0<w u.P u.r*(-u.x):=by
    linarith only [hh,mul_pos (mul_pos u.clock h.pos) (sq_pos_of_ne_zero (u.offset h).ne)]
  exact pos_of_mul_pos_left hu (neg_nonneg.mpr (u.offset h).le)
theorem turning (h:v.Prime) (p:Plane):
    determinant u.A*((1+u.r^2)-L u.P u.r*Z u.r p)= -u.k*u.x^2*(u.map p).2 := by
  have hg:=u.root h
  unfold Base.cubic at hg
  have hk : AlignMark.turn u.P.W p (u.r,1)=(1+u.r^2)-L u.P u.r*Z u.r p:=by
    simp [AlignMark.turn,jac,wedge,act,Base.W,SecWeak.S,Z,L]
    linear_combination -2*p.2*hg
  rw [←hk,←AlignMark.forward_moment u.frame,u.line h,Well.F,v.terms h.unit]
  simp [AlignMark.turn,jac,wedge,act,Offset.Raw.make,map];ring
theorem relation (h:v.Prime) (p:Plane) :
    1+u.r^2-L u.P u.r*Z u.r p=(1+u.r^2)*(u.map p).2:=by
  have hz:=u.turning h 0
  simp [Z,map,act_zero,Well.M,Well.pole] at hz
  apply mul_left_cancel₀ u.mirror.ne
  linear_combination u.turning h p-(u.map p).2*hz
theorem boundary (h:v.Prime) : 0<L u.P u.r ∧ 0<cap u.P u.r := by
  have hv:=u.relation h (1,0)
  rw [map,u.peg] at hv
  simp [Well.pole,Z] at hv
  have ha:0<1+u.r^2:=by positivity
  constructor
  · linarith only [hv,mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ h.right) ha]
  unfold cap;rw [hv]
  exact mul_pos ha (inv_pos.mpr (zero_lt_one.trans h.right))
end Chambers.Sct.Rich.Vessel
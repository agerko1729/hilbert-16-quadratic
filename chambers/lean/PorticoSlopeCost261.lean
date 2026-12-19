import PorticoArea261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z w:Data} {s r:ℝ}
def Axis (u z:Data) (r:ℝ):=∃v w : Plane,v≠0 ∧ w≠0 ∧ ∀p,cost u z r p=0 →wedge v p=0 ∨ wedge w p=0
lemma axis_one (he:∀p,cost u z r p=p.2^2*(p.1-t*p.2)^2):Axis u z r:=by
  refine ⟨(1,0),(t,1),by simp,by simp,fun p hp=>?_⟩
  rw [he] at hp
  rcases mul_eq_zero.mp hp with h|h
  · left;simp [wedge,sq_eq_zero_iff.mp h]
  right;unfold wedge;dsimp;linarith only [sq_eq_zero_iff.mp h]
lemma axis_two (hn:x≠0) (he:∀p,cost u z r p=x*(p.1-t*p.2)^2*(p.1-s*p.2)^2):Axis u z r:=by
  refine ⟨(t,1),(s,1),by simp,by simp,fun p hp=>?_⟩
  rw [he] at hp
  rcases mul_eq_zero.mp hp with h|h
  · left;unfold wedge;dsimp;linarith only [sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hn)]
  right;unfold wedge;dsimp;linarith only [sq_eq_zero_iff.mp h]
lemma axis_vertical (he:∀p,cost u z r p=p.2^4):Axis u z r:=by
  refine ⟨(1,0),(1,0),by simp,by simp,fun p hp=>?_⟩
  rw [he] at hp
  left;simp only [wedge,one_mul,zero_mul,sub_zero]
  exact (pow_eq_zero_iff (by decide:4≠0)).mp hp
def top:Data:=((0,0),(3,0))
lemma cost_top:cost u top 0 p=p.2^4:=by unfold cost top a b c d;ring
lemma vertical (h:Guard (model u) K) (hh:∀p∈rim K,vel (model u) p=0 →p.2=0):
    Current (model u) (delta top) (pose (torsion u top 0) 0) K:=by
  refine ⟨factor,pose_D,fun p=>by rw [formula,cost_top];positivity,?_,?_⟩
  · refine (line_finite h (show (1,0)≠(0:Plane) by simp)).subset ?_
    rintro p ⟨hp,he⟩
    rw [formula,cost_top] at he
    exact ⟨hp,by simp [wedge,(pow_eq_zero_iff (by decide:4≠0)).mp he]⟩
  intro p hp he
  simp [pose,torsion,top,a,b,c,d,hh p hp he]
lemma axis_go (h:Guard (model u) K) (hh:∀p∈rim K,vel (model u) p=0 →p.1=t*p.2 ∧ p.2≠0)
    (hd:∀p,cost u z r p=p.2^2*(p.1-t*p.2)^2):
    Current (model u) (delta z) (pose (torsion u z r) r) K:=by
  apply current h (by intro p;rw [hd];positivity) (axis_one hd)
  intro p hp he
  obtain ⟨ht,hn⟩:=hh _ hp he
  exact ⟨by rw [hd,ht,sub_self,zero_pow (by decide:2≠0),mul_zero],hn⟩
lemma axis_both (h:Guard (model u) K) (hh:∀p∈rim K,vel (model u) p=0 →p.1=t*p.2 ∧ p.2≠0)
    (hi:0<x) (hd:∀p,cost u z r p=x*(p.1-t*p.2)^2*(p.1-s*p.2)^2):
    Current (model u) (delta z) (pose (torsion u z r) r) K:=by
  apply current h (by intro p;rw [hd];positivity) (axis_two hi.ne' hd)
  intro p hp he
  obtain ⟨ht,hn⟩:=hh _ hp he
  exact ⟨by rw [hd,ht,sub_self,zero_pow (by decide:2≠0),mul_zero,zero_mul],hn⟩
lemma plus_cost:cost u (two u x y) 1 p=a u*(p.1-x*p.2)^2*(p.1-y*p.2)^2:=by
  simp [cost,two,a,b,c,d];ring
def stand (u:Data) (t:ℝ):Data:=((0,-4*t),(3*t^2-1,(3*b u+2*d u-1)/c u))
lemma stand_cost (ha:a u=0) (hc:c u≠0):cost u (stand u t) (1/c u) p=p.2^2*(p.1-t*p.2)^2:=by
  unfold cost;rw [ha];unfold stand a b c d at *;dsimp;field_simp;ring
end Data
end Chambers.Portico

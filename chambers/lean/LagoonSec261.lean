import LagoonCone261
import LagoonBranch261

/-! Direct linear normalization by the secant to a selected
    saddle of the weak reciprocal chart. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
abbrev Sec:=Sheet
namespace Sec
variable (c:Sec)
def q:=c.1.1
def r:=c.1.2
def ω:=c.2.1
def β:=c.2.2
def m:=(1-c.r)/c.r
def α:=(1-c.r)/c.ω
def idx:= -c.m*(1+c.α^2)
def d:=c.α*((1+2*c.q)*c.r+c.β)/c.r
def A:=1+2*c.α^2-c.d*c.α-c.idx
def B:= -c.α^2+c.d*c.α-c.q*c.idx
def C:=c.α*(c.A-1+c.q*c.idx)
def model:Base:=(((c.A,c.B),(c.C+c.d,c.d)),0)
def mat:Matrix2:=((c.m*c.r,c.m),(-c.m*(c.α+c.ω),-c.m*c.α))
def last:=(1-c.r+c.ω^2)/c.m-c.q*c.r^2-c.β*c.r
def rect:=Rectangle.R c.q c.β c.last (c.ω^2) 0
def Live:=0<c.r ∧ c.r≠1 ∧ 0<c.ω
variable {c}
namespace Live
variable (h:c.Live)
include h
theorem nm:c.m≠0:=div_ne_zero (sub_ne_zero.mpr h.2.1.symm) h.1.ne'
theorem na:c.α≠0:=div_ne_zero (sub_ne_zero.mpr h.2.1.symm) h.2.2.ne'
theorem radii:c.α*c.ω=1-c.r:=div_mul_cancel₀ _ h.2.2.ne'
theorem scale:c.m*c.r=1-c.r:=div_mul_cancel₀ _ h.1.ne'
theorem direct:0<determinant c.mat:=by
  have he:determinant c.mat=c.m^2*c.ω*(1+c.α^2):=by
    unfold determinant wedge mat;linear_combination -c.m^2*c.α*h.radii
  rw [he];exact mul_pos (mul_pos (sq_pos_of_ne_zero h.nm) h.2.2) (by positivity)
theorem peg:act c.mat (1,0)=Sheet.point c.r:=by
  ext <;>simp [mat,act,Sheet.point,m] <;>field_simp [h.1.ne']
set_option maxHeartbeats 3000000 in
theorem push:Pushes c.mat 0 (c.ω • c.model.W) c.rect:=by
  apply Binest.push_vel h.direct.ne'
  intro p
  rw [add_zero,show vel (c.ω • c.model.W) p=c.ω • vel c.model.W p from smul_hom ..]
  have hr:=h.1.ne'
  have hw:=h.2.2.ne'
  have hn:=sub_ne_zero.mpr h.2.1.symm
  ext <;>simp [mat,act,rect,Rectangle.R,model,Base.W,Base.a,Base.b,Base.h,Base.d,SecWeak.S,vel,hom] <;>
    simp only [Sec.last,C,A,B,d,idx,α,m] <;>field_simp <;>ring
end Live
end Sec
end Lagoon

namespace Sheet
open Lagoon (Sec)
variable (a:Sheet)
def arm (x:ℝ):Sec:=((a.q,x),(a.ω,a.B))
variable {a}
theorem Valid.arm (h:a.Valid) (hx:0<x) (hn:x≠1):(a.arm x).Live:=⟨hx,hn,h.frequency⟩
theorem Valid.rect (h:a.Valid) (hx:0<x) (hn:x≠1) (hp:x∈a.poles):(a.arm x).rect=a.F 0:=by
  have he:=a.at_point 0 hx.ne'
  rw [(a.prod_eq _).mpr hp,mul_zero,zero_div] at he
  have ht:=congrArg Prod.fst he
  simp [F,vel,hom,point] at ht
  have hl:(a.arm x).last=a.C:=by
    change (1-x+a.ω^2)/((1-x)/x)-a.q*x^2-a.B*x=a.C
    rw [h.sqω]
    field_simp [hx.ne',sub_ne_zero.mpr hn.symm] at ht ⊢
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn.symm)
    linear_combination -ht
  unfold Sec.rect
  rw [hl,show (a.arm x).ω=a.ω from rfl,h.sqω];rfl
end Sheet
end Chambers.Sct.Inlet

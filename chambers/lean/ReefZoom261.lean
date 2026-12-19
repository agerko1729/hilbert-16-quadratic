import ReefBase261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Zoom
open Chambers.Affine
variable {f:Coeff} {p:Raw} {m:Plane}
def H (m:Plane):= -m.1
def A (m:Plane):=m.2
def M (m:Plane):Matrix2:=((1/H m,0),(0,1/A m))
def read (f:Coeff) (m:Plane):Site:=(((f 3,f 4*A m/H m),f 5*(A m/H m)^2),det f m/(H m)^2,tr f m/H m)
structure Fit (p:Raw) (m:Plane):Prop where
  g:0<p.g
  y:0<A m
  eq:vel p.make m=0
namespace Fit
variable (hl:Fit p m)
include hl
theorem prod:H m*A m=p.g:=by
  have hh:=congrArg Prod.snd hl.eq
  simp [vel,hom,Raw.make] at hh
  unfold H A; linarith only [hh]
theorem x:0<H m:=pos_of_mul_pos_left (hl.prod.symm ▸ hl.g) hl.y.le
theorem front:0<Affine.determinant (M m):=by
  simp only [Affine.determinant,wedge,M,zero_mul,sub_zero]
  exact mul_pos (one_div_pos.mpr hl.x) (one_div_pos.mpr hl.y)
theorem target:act (M m) m+0=mark:=by
  have ha:m.1≠0:=neg_ne_zero.mp hl.x.ne'
  have hb:m.2≠0:=hl.y.ne'
  ext <;> simp [act,M,mark,H,A,ha,hb]
theorem pushes:Pushes (M m) 0 ((1/H m) • p.make) (Base.run (read p.make m)):=by
  apply Binest.push_vel hl.front.ne'
  intro w
  have ha:m.1≠0:=neg_ne_zero.mp hl.x.ne'
  have hb:m.2≠0:=hl.y.ne'
  have ht:=congrArg Prod.fst hl.eq
  simp [vel,hom,Raw.make] at ht
  have he:p.j= -(p.d*m.1+p.e*m.2+p.q*m.1^2+p.B*m.1*m.2+p.C*m.2^2):=by linarith only [ht]
  ext <;> simp [act,M,Base.run,Base.a,Base.b,Base.c,Base.h,Base.t,fieldAt,raw,read,vel,hom,tr,det,Raw.make,he,←hl.prod,H,A]
  all_goals field_simp <;> ring
theorem label (h:p.make∈U):JoinedIn U p.make (Base.run (read p.make m)):=by
  have hs:=joined_scale h (one_div_pos.mpr hl.x)
  exact hs.trans (hl.pushes.joined hl.front hs.target_mem)
theorem score:Base.test (read p.make m)=(Tests.chart p).score*(A m/H m)^2:=by
  change (1-p.q)*(1+2*p.q)^2*(p.C*(A m/H m)^2)+p.q*(1+p.q)*(p.B*A m/H m)^2=
   ((1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*p.B^2)*(A m/H m)^2
  ring
theorem glimpse:ContinuousAt (fun w:Coeff×Plane=>read w.1 w.2) (f,m):=by
  have hh:=hl.x.ne'
  have ha:=pow_ne_zero 2 hh
  unfold read A H det tr at *
  fun_prop (disch:=assumption)
end Fit
end Zoom
end Chambers.Rock.Reef
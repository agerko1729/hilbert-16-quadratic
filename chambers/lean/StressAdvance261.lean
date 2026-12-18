import StressEdges261
/-! Tangent coordinates on the fixed vertical divergence
slice. All short comparison paths are polynomial. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias)
variable (P : SecPair.Base) (s : Diff)

def lead := P.a*s.C+P.d*s.H
def mix := -(P.d-P.r*P.u)*s.C+P.d*s.W+bias P*s.H
def tail := P.v*s.C+bias P*s.W
def sample (z : ℝ) := lead P s*z^2+mix P s*z+tail P s
def pos := ∀p : Plane,p≠0 → 0<lead P s*p.1^2+mix P s*p.1*p.2+tail P s*p.2^2
theorem pos.strict (h : pos P s) : Step.strict P (-s) := by
  intro z hz
  convert h _ hz using 1
  simp [lead,mix,tail,Diff.m,Diff.C,Diff.H,Diff.W];ring

def prescribe (P : SecPair.Base) (B C : ℝ) : Diff :=
  let w:=(C-P.v)/bias P
  ((B+P.d-P.r*P.u-P.d*w)/bias P,w,1)
theorem prescribed (A B C : ℝ) (h : bias P≠0)
    (he : A*bias P^2-B*P.d*bias P+C*P.d^2=D P) :
    let F:=prescribe P B C
    lead P F=A ∧ mix P F=B ∧ tail P F=C := by
  let F:=prescribe P B C
  have hb : mix P F=B:=by simp [mix,F,prescribe,Diff.C,Diff.H,Diff.W];field_simp;ring
  have hc : tail P F=C:=by simp [tail,F,prescribe,Diff.C,Diff.W];field_simp;ring
  refine ⟨?_,hb,hc⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  change lead P F*bias P^2=_
  rw [←hb,←hc] at he
  unfold lead mix tail D at *
  rw [show F.C=1 from rfl] at he ⊢
  linear_combination -he

def r' := (s.C*P.r^2-3*s.H*P.r-s.B)/root P
def x' := s.C-r' P s
def u' := 3*s.H-s.C*P.r+(P.r-P.x)*r' P s
def a' (_P : SecPair.Base) (s : Diff) := -2*s.H
def w' := 2*s.H-u' P s
def y' := s.H-u' P s
def g' := 4*u' P s-2*P.x*x' P s
def f' := lead P s+3*tail P s
def line (t : ℝ) : SecPair.Base := ((P.x+t*x' P s,P.u+t*u' P s),
    (P.r+t*r' P s,P.v+t*s.H+t^2*x' P s*r' P s/3))
def sec (t : ℝ) : Diff := (s.H+t*x' P s*r' P s/3,s.W-t*r' P s*u' P s/3,s.C)
theorem motion (hr : root P≠0) : -P.u*r' P s-P.r*u' P s=s.B := by
  have hh : r' P s*root P=s.C*P.r^2-3*s.H*P.r-s.B:=div_mul_cancel₀ _ hr
  unfold u' root at *
  linear_combination -hh
theorem movement (hr : root P≠0) :
    L P*root P*r' P s=s.C*(1+P.r^2)*root P-3*sample P s P.r := by
  have hh : r' P s*root P=s.C*P.r^2-3*s.H*P.r-s.B:=div_mul_cancel₀ _ hr
  rw [show L P*root P*r' P s=L P*(r' P s*root P) by ring,hh]
  unfold L Bench.lamp root sample lead mix tail Diff.B d bias a SecWeak.A;ring
theorem start : line P s 0=P := by simp [line,x,u,r,v]
theorem sec0 : sec P s 0=s := by simp [sec,Diff.H,Diff.W,Diff.C]
theorem trace (t : ℝ) : (line P s t).d=P.d+t*s.C := by
  change P.x+t*x' P s+(P.r+t*r' P s)=P.x+P.r+t*s.C
  unfold x';ring
theorem peg (t : ℝ) : (line P s t).a=P.a-2*t*(sec P s t).H := by
  unfold a SecWeak.A
  change P.v+t*s.H+t^2*x' P s*r' P s/3+1-(P.u+t*u' P s)-(P.x+t*x' P s)*(P.r+t*r' P s)=_
  unfold u' sec x' Diff.H;ring
theorem fixed (t : ℝ) : bias (line P s t)=bias P := by
  unfold bias
  rw [peg]
  change 1-_-2*(P.v+t*s.H+t^2*x' P s*r' P s/3)=_
  simp [sec,Diff.H];ring
theorem base_sec (t : ℝ) (hr : root P≠0) :
    -(line P s t).r*(line P s t).u= -P.r*P.u+t*(sec P s t).B := by
  have hh:=motion P s hr
  unfold Diff.B at hh
  change -(P.r+t*r' P s)*(P.u+t*u' P s)= -P.r*P.u+t*(3*(s.W-t*r' P s*u' P s/3)-s.C)
  linear_combination t*hh
theorem line_cont : Continuous (line P s) := by unfold line;fun_prop
theorem correction (t : ℝ) : (line P s t).v=P.v+t*(sec P s t).H := by
  change P.v+t*s.H+t^2*x' P s*r' P s/3=P.v+t*(s.H+t*x' P s*r' P s/3);ring

def outLink (t : ℝ) : Step := ((line P s t,-sec P s t),t)
def inLink (t : ℝ) : Step := ((P,-sec P s (-t)),t)
theorem outFit (t : ℝ) (hr : root P≠0) : (outLink P s t).matchAt P := by
  change 1-P.a=1-(line P s t).a+2*t*(-(sec P s t).H) ∧
    -P.r*P.u= -(line P s t).r*(line P s t).u+t*(-sec P s t).B ∧
    P.d=(line P s t).d+t*(-s.C) ∧ P.v=(line P s t).v+t*(-(sec P s t).H)
  rw [peg,base_sec P s t hr,trace,correction]
  simp [Diff.B,Diff.C,Diff.W];constructor <;> ring
theorem inFit (t : ℝ) (hr : root P≠0) : (inLink P s t).matchAt (line P s (-t)) := by
  change 1-(line P s (-t)).a=1-P.a+2*t*(-(sec P s (-t)).H) ∧
    -(line P s (-t)).r*(line P s (-t)).u= -P.r*P.u+t*(-sec P s (-t)).B ∧
    (line P s (-t)).d=P.d+t*(-s.C) ∧ (line P s (-t)).v=P.v+t*(-(sec P s (-t)).H)
  rw [peg,base_sec P s (-t) hr,trace,correction]
  simp [Diff.B,Diff.C,Diff.W];constructor <;> ring

end Chambers.Fence.Crowd.Stress

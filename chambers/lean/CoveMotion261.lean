import CoveUnits261

/-! Coordinate and speed changes for the physical
    trajectories on the affine collision surface. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane}
def u (b:Plane) (x y:ℝ):=r b*x+M b*y
def w (b:Plane) (x y:ℝ):= -x+r b*y
def point (b:Plane) (x y:ℝ):Plane:=(-T b+W b*u b x y,A b+P b*w b x y)
def U (b m:Plane):=(m.1+T b)/W b
def V (b m:Plane):=(m.2-A b)/P b
def coordX (b m:Plane):=(r b*U b m-M b*V b m)/L b
def coordY (b m:Plane):=(U b m+r b*V b m)/L b
def runX (b:Plane) (x y:ℝ):= -y*(1-x-a b*y)
def runY (b:Plane) (x y:ℝ):=x*(1-x)+d b*x*y+(1+D b)*y^2
namespace Chart
variable (h:Chart b)
include h
theorem reconstruct (m:Plane):point b (coordX b m) (coordY b m)=m:=by
  have hh:0<r b^2+M b:=h.determinant.symm ▸ h.1.scale
  unfold point coordX coordY U V u w
  rw [←h.determinant]
  refine Prod.ext ?_ ?_
  all_goals dsimp only;field_simp [h.wp.ne',h.pp.ne'];ring
theorem whereY (m:Plane):m.2=P b*(1-coordX b m+r b*coordY b m)-n b:=by
  have he:=congrArg Prod.snd (h.reconstruct m)
  unfold point w at he
  unfold P at he ⊢
  dsimp only at he;linarith only [he]
theorem level:(plan b).field.eval (-T b,A b)=0:=by
  have he:0<(plan b).A:=h.pos
  have hh:=factor (p:=plan b) he h.1.qp h.weak (A b)
  have hz:(plan b).R (A b)=0:=by
    rw [Confinement.Rpoly_eq _ h.pos.ne',show (plan b).A=A b from rfl,sub_self,zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero 2 h.pos.ne')
  have hy:(plan b).xNull (A b)= -T b:=by
    rw [Params.xNull_eq]
    change -A b*T b/A b=_
    field_simp [h.pos.ne']
  rw [←hy,Params.field_nullcline _ h.pos.ne',hz];rfl
theorem horizontal_rate (s t:ℝ):((plan b).field.eval (-T b+W b*s,A b+P b*t)).1=
    W b^2*(N b*s+(N b*r b-M b)*t+Q b*s^2+B b*s*t+(Q b*X b-1)*t^2):=by
  have ht:=congrArg Prod.fst h.level
  rw [Params.field_eval] at ht ⊢
  unfold plan at *
  dsimp only [Prod.fst_zero] at ht ⊢
  linear_combination ht - W b*s*h.inverse - W b*s*h.amp + t*h.corner +
    W b^2*t^2*h.side - (C b*t^2*(P b+B b*W b)+W b*s*t)*h.slope
theorem vertical_rate (s t:ℝ):((plan b).field.eval (-T b+W b*s,A b+P b*t)).2=
    W b*P b*(H b*s-N b*t+s*t):=by
  have ht:=congrArg Prod.snd h.level
  rw [Params.field_eval] at ht ⊢
  dsimp only [Prod.snd_zero] at ht ⊢
  linear_combination ht + P b*t*h.amp - W b*s*h.amp₂
theorem expansion (x y:ℝ):
    N b*u b x y+(N b*r b-M b)*w b x y+Q b*u b x y^2+
    B b*u b x y*w b x y+(Q b*X b-1)*w b x y^2=u b (runX b x y) (runY b x y):=by
  have hk:1+D b=M b+b.1*b.2:=by linarith only [h.shift]
  have hn:N b*L b=r b*(M b-1):=by
    rw [←h.determinant]
    linear_combination M b*h.horizontal - r b*h.vertical
  have he:=h.1.balance
  unfold runX runY u w a d B
  rw [hk]
  unfold M L at *
  rw [←h.square] at hn he ⊢
  linear_combination y*hn+y^2*(1+(2-b.2)*r b^2)*he
theorem expansion₂ (x y:ℝ):H b*u b x y-N b*w b x y+u b x y*w b x y=w b (runX b x y) (runY b x y):=by
  have hk:1+D b=M b+b.1*b.2:=by linarith only [h.shift]
  unfold runX runY u w a d;rw [hk]
  have he:=h.vertical
  unfold M at he ⊢
  rw [←h.square] at he ⊢
  linear_combination x*h.horizontal+y*he
theorem eval (x y:ℝ):(plan b).field.eval (point b x y)=
    (W b^2*u b (runX b x y) (runY b x y),W b*P b*w b (runX b x y) (runY b x y)):=by
  refine Prod.ext ?_ ?_
  · rw [point,h.horizontal_rate,h.expansion]
  rw [point,h.vertical_rate,h.expansion₂]
end Chart
end Chambers.Sct.Jump.Shoal.Cove

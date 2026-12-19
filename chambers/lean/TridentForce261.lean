import TrioAxis261
import AscendBasinUnique261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles Confinement One.Stable Ascend
open Offset (Raw)
open Chambers.Affine (sizes)
open Bautin (model)
variable {p:Params} {m:Plane}
open Ascend.Basin (Area axis_zero)
open FourCycles.Oblique (NegativeFrame)
variable (s:NegativeFrame p)

theorem kfast (hc:0<p.C):1<p.k*s.r:=by
  have hs:0<s.r*(p.k*s.r-1):=by rw [←s.root] at hc;nlinarith only [hc]
  exact sub_pos.mp (pos_of_mul_pos_right hs s.positive.le)
theorem choose_plus (hc:0<p.C):s.r=Oblique.plus p:=by
  have hu:=kfast s hc
  have hk:0<p.k:=pos_of_mul_pos_left (zero_lt_one.trans hu) s.positive.le
  have he:Oblique.disc p=(2*p.k*s.r-1)^2:=by unfold Oblique.disc;rw [←s.root];ring
  unfold Oblique.plus
  rw [he,Real.sqrt_sq (by linarith only [hu]),eq_div_iff (by positivity)]
  ring
def Cx (y:ℝ):=p.q*p.A*p.t/y+(p.k*s.r-1)*y-(1-p.A)-p.q*Oblique.f p s.r
def Cy (y:ℝ):= -p.A*p.t/y-s.r*y-Oblique.f p s.r
def dx (y:ℝ):= -p.q*p.A*p.t/y^2+p.k*s.r-1
def dy (y:ℝ):= p.A*p.t/y^2-s.r
theorem negSign:Oblique.σ p s.r= -1:=ite_eq_left s.det
theorem axis (y:ℝ):tilt s (p.xNull y,y)=(-Cx s y,Cy s y):=by
  simp only [tilt,Oblique.chart,Oblique.lin,negSign,p.xNull_eq,Cx,Cy,Prod.mk.injEq]
  constructor <;> ring
theorem xy {y:ℝ} (hy:y≠0):p.R y=Oblique.G p s.r-Cx s y*Cy s y:=by
  have he:=congrArg Prod.snd (Oblique.raw_velocity p s.r s.root s.det.ne (p.xNull y,y))
  rw [p.field_nullcline hy,←tilt,axis] at he
  simp [Oblique.lin,negSign,Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval,Oblique.raw] at he
  linarith only [he]
theorem gradient {y:ℝ} (hy:y≠0):slope p y= -(dx s y*Cy s y+Cx s y*dy s y):=by
  have hg: (1-(1-2*p.q)*s.r)*Oblique.f p s.r= -((1-p.A)*s.r+p.e):=by
    change Oblique.c p s.r*_ = _
    rw [Oblique.f,mul_div_cancel₀ _ s.det.ne]
  unfold dx dy Cx Cy Confinement.slope c₁ c₂
  rw [←s.root]
  unfold Params.k
  field_simp
  linear_combination y^3*hg
end Chambers.Trident
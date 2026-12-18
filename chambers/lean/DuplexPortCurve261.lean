import DuplexDirection261
import DuplexPortSurface261

/-! Integrating the forward direction on the weak sheet.
The free linear coefficient allows a generic curve missing
the order-three point at the terminal radius. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Two (Bay model)
open Ascend (fit sheet score)
variable {p : Params} {u x : ℝ}

def chip (p : Params) := (1-2*p.q)*p.C/p.q
def unitE (p : Params) (x : ℝ) := (flow p x)^(1/p.k)
def along (p : Params) (u x : ℝ) := chip p*(x-1)+u*unitE p x
def gauge (p : Params) := (p.e-chip p*(p.A-1))/unitE p p.A
def track (p : Params) (u x : ℝ) := Ascend.liftSheet p (x,along p u x)
def train (p : Params) (u x : ℝ) := fit p (track p u x)
theorem along_flow (h : Bay p) (hp : 0<x) (hg : 0<flow p x) :
    HasDerivAt (along p u) (slopeE (train p u x)) x := by
  have hh : HasDerivAt (flow p) (-p.k) x := by
    convert (hasDerivAt_const x (1+p.q)).sub ((hasDerivAt_id' x).const_mul p.k) using 1 <;> first | rfl | ring
  have he : HasDerivAt (unitE p) (-unitE p x/flow p x) x := by
    convert hh.rpow_const (p:=1/p.k) (.inl hg.ne') using 1 <;> try rfl
    rw [Real.rpow_sub hg,Real.rpow_one]
    unfold unitE
    field_simp [h.k.ne',hg.ne']
  have hx := (add_pos zero_lt_one hp).ne'
  have hc := (((hasDerivAt_id' x).sub_const 1).const_mul (chip p)).add (he.const_mul u)
  have hv : -(p.k*x-1-p.q)=flow p x := by unfold flow;ring
  change HasDerivAt _ (((1-2*p.q)*p.C-along p u x/(1+x))/(-(p.k*x-1-p.q)/(1+x))) x
  rw [hv]
  convert hc using 1 <;> try rfl
  unfold along chip
  field_simp [hg.ne',h.q.ne',hx]
  unfold flow Params.k;ring

theorem track_flow (h : Bay p) (hp : 0<x) (hg : 0<flow p x) :
    HasDerivAt (track p u) (tangent (train p u x)) x := by
  have hh := along_flow (u:=u) h hp hg
  have he := (hasDerivAt_const x ((1+p.q)*p.t^2)).sub
    ((hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_mul p.C).add hh))
  have ha : HasDerivAt (fun y => Ascend.ceiling p y (along p u y))
      (-2*p.C*x-along p u x-x*slopeE (train p u x)) x := by
    convert he using 1 <;> try rfl
    simp only [Pi.add_apply];ring
  exact (hasDerivAt_id' x).prodMk (hh.prodMk ha)

theorem track_reg (hg : 0<flow p x) : AnalyticAt ℝ (track p u) x := by
  have hv : ContDiffAt ℝ ω (flow p) x := by unfold flow;fun_prop
  have he : ContDiffAt ℝ ω (unitE p) x := hv.rpow_const_of_ne hg.ne'
  apply ContDiffAt.analyticAt
  unfold track Ascend.liftSheet Ascend.ceiling along
  fun_prop

theorem track_cont (h : Bay p) (u : ℝ) : Continuous (track p u) := by
  have hv : Continuous (flow p) := by unfold flow;fun_prop
  have he : Continuous (unitE p) := by
    unfold unitE;exact hv.rpow_const (fun _ => .inr (one_div_pos.mpr h.k).le)
  unfold track Ascend.liftSheet Ascend.ceiling along
  fun_prop
theorem along_start (hg : 0<flow p p.A) : along p (gauge p) p.A=p.e := by
  have he : unitE p p.A≠0 := (Real.rpow_pos_of_pos hg _).ne'
  unfold along gauge
  rw [div_mul_cancel₀ _ he];ring
theorem train_start (h : Wall p) (hg : 0<flow p p.A) : train p (gauge p) p.A=p := by
  change sheet p (p.A,along p _ _)=p
  rw [along_start hg,h.focus.sheet_eq]

theorem sheet_beta (h : Bay p) {a e : ℝ} (ha : 0<a) :
    (sheet p (a,e)).β=(p.C+(1+p.q)*p.t^2)*(1-a)-e := by
  have hh := (sheet p (a,e)).interpolate_e ha h.range.2.2.2
  have hk : (sheet p (a,e)).α=0 := by unfold Params.α;rw [sheet_root h ha];simp
  rw [hk,sub_zero] at hh
  change e=(p.C+(1+p.q)*p.t^2)*(1-a)-(sheet p (a,e)).β at hh
  linarith only [hh]
theorem sheet_score (h : Bay p) {a e : ℝ} (ha : 0<a) :
    score (sheet p (a,e))=(p.q*a-p.k)*((p.C+(1+p.q)*p.t^2)*(1-a)-e)+p.k*(1+a)^2*p.θ := by
  rw [score,sheet_beta h ha];rfl

theorem roof_inj (h : Bay p) (hq : 1/3<p.q) : Function.Injective (fun u => score (train p u (roof p))) := by
  intro x y he
  have hg := (sub_pos.mpr (roof_index hq)).ne'
  have ha := roof_pos h
  have hh : unitE p (roof p)≠0 := (Real.rpow_pos_of_pos (flow_pos h hq le_rfl) _).ne'
  change score (sheet p (roof p,along p x (roof p)))=score (sheet p (roof p,along p y (roof p))) at he
  rw [sheet_score h ha,sheet_score h ha] at he
  have ht := mul_left_cancel₀ hg (add_right_cancel he)
  exact mul_right_cancel₀ hh (add_left_cancel (sub_right_inj.mp ht))
end Chambers.Fence.Port
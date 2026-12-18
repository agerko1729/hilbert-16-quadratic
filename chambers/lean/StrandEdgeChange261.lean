import StrandEdgeSide261

/-! An energy primitive on the part above the
    first turn. A constant extension below it
    gives an ordinary differentiable function. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
def raw (p:Params) (y:ℝ):=2*y^(-2*p.q)/y*p.R y
def pot (p:Params) (b y:ℝ):=∫ t in (0:ℝ)..y,raw p (max b t)
theorem pot_rate {b y:ℝ} (hb:0<b) (hy:b≤y):HasDerivAt (pot p b) (raw p y) y:=by
  have hc:Continuous (fun x:ℝ=>raw p (max b x)):=by
    rw [continuous_iff_continuousAt]
    intro x
    have hi:0<max b x:=hb.trans_le (le_max_left ..)
    have hu:ContinuousAt (raw p) (max b x):=by
      have ho:ContinuousAt p.R (max b x):=(slope_deriv p hi.ne').continuousAt
      have ht:= (Real.hasDerivAt_rpow_const (p:= -2*p.q) (.inl hi.ne')).continuousAt
      exact ((continuousAt_const.mul ht).div continuousAt_id hi.ne').mul ho
    exact hu.comp (f:=fun x:ℝ=>max b x) (continuous_const.max continuous_id).continuousAt
  have he:HasDerivAt (pot p b) (raw p (max b y)) y:=intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rwa [max_eq_right hy] at he
def energy (p:Params) (b:ℝ) (z:Plane):=speed p z^2*z.2^(-2*p.q)-pot p b z.2
theorem regular {w:Plane} {b:ℝ} (hb:0<b) (hy:b≤w.2):ContinuousAt (energy p b) w:=by
  have hh:=hb.trans_le hy
  have hu:ContinuousAt (speed p) w:=by unfold speed;fun_prop (disch:=positivity)
  have he:ContinuousAt (fun z:Plane=>z.2^(-2*p.q)) w:=
    (Real.hasDerivAt_rpow_const (p:= -2*p.q) (.inl hh.ne')).continuousAt.comp (f:=Prod.snd) continuousAt_snd
  exact ((hu.pow 2).mul he).sub ((pot_rate hb hy).continuousAt.comp (f:=Prod.snd) continuousAt_snd)

theorem equation (hq:0<p.q) {w:Plane} (hy:0<w.2):
    (p.field.eval w).1-2*D p*speed p w/w.2=p.q*speed p w^2+p.h w.2*speed p w+p.R w.2:=by
  rw [Params.field_eval,Params.R_expand _ hy.ne']
  dsimp only
  unfold speed D Params.h Params.t
  field_simp;ring

open Wire
variable {m:Plane} {j b t:ℝ} (s:Rail v m j b)
def rate (t:ℝ):=j*s.y t*speed (decode v) (s.z t)
theorem drops (ht:t≤0):rate s t≤0:=by
  rw [rate,mul_right_comm]
  exact mul_nonpos_of_nonpos_of_nonneg (descends s ht) (s.pos.trans_le (above s ht)).le
theorem ordinate (ht:t≤0):HasDerivAt s.y (rate s t) t:=by
  have hs:HasDerivAt s.y (j*((decode v).field.eval (s.z t)).2) t:=(velocity s ht).snd
  rw [vertical (w:=s.z t) (s.pos.trans_le (above s ht)).ne',←mul_assoc] at hs
  exact hs

theorem speed_rate (hq:0<(decode v).q) (ht:t≤0):
    HasDerivAt (speed (decode v) ∘ s.z) (j*((decode v).q*speed (decode v) (s.z t)^2+
    (decode v).h (s.y t)*speed (decode v) (s.z t)+(decode v).R (s.y t))) t:=by
  have hy:=s.pos.trans_le (above s ht)
  have hx:HasDerivAt (fun i:ℝ=>(s.z i).1) (j*((decode v).field.eval (s.z t)).1) t:=(velocity s ht).fst
  refine (hx.fun_add ((hasDerivAt_const t (2*D (decode v))).fun_div (ordinate s ht) hy.ne')).congr_deriv ?_
  have he:=equation (w:=s.z t) hq hy
  unfold rate Rail.y at *
  rw [←he]
  field_simp;ring

def run (t:ℝ):= -j*energy (decode v) b (s.z t)
def grad (t:ℝ):= -2*j*speed (decode v) (s.z t)*(s.y t)^(-2*(decode v).q)*((decode v).h (s.y t)/s.y t)

theorem run_rate (hq:0<(decode v).q) (ht:t≤0):HasDerivAt (run s) (grad s t*rate s t) t:=by
  have hy:=s.pos.trans_le (above s ht)
  have hb:=ordinate s ht
  have ha:=(Real.hasDerivAt_rpow_const (p:= -2*(decode v).q) (.inl hy.ne')).comp _ hb
  have hc:= (pot_rate (p:=decode v) s.pos (above s ht)).comp _ hb
  refine (((((speed_rate s hq ht).pow 2).fun_mul ha).fun_sub hc).const_mul (-j)).congr_deriv ?_
  simp only [comp_apply,Pi.pow_apply,raw,rate,grad,Real.rpow_sub hy,Real.rpow_one]
  field_simp;ring

end Edge
end Chambers.Sct.Jump.Fade

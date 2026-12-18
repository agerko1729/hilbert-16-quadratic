import RimPatch261
import FourCycles.SaddleFlight

/-! Radial faces of the upper hyperbola chart. The shifted
field has its equilibrium on the critical ordinate. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Hyperbola
open Chambers.Affine
open FourCycles (Params)
open FourCycles.Saddle (S W heightD)
variable {p : Params} {f : Coeff} {d : ℝ}

def center (p : Params) : Plane := (-1/(1+2*p.q),p.A)

structure Shifted (f : Coeff) (p : Params) : Prop where
  range : p.saddleRange
  forward : 0<1+2*p.q
  speed : ∀ x, vel f x = p.field.eval (x+center p)

theorem Shifted.y (h : Shifted f p) (z : Plane) :
    (vel f z).2 = (p.A+z.2)*z.1+(center p).1*z.2 := by
  rw [h.speed,Params.field_eval]
  simp [center];ring

def vertical (d : ℝ) (hd : d^2=1) : Face := ⟨(0,d),by intro h;have h' : d=0:=congrArg Prod.snd h;simp [h'] at hd⟩

theorem axes (hd : d^2=1) (q : Plane) :
    (vertical d hd).X q=d*q.2 ∧ (vertical d hd).Y q= -d*q.1 := by
  simp [vertical,Face.X,Face.Y,Face.N,Face.M,inv,perp,determinant,adj,wedge,act,←pow_two,hd]

theorem Shifted.has_face (h : Shifted f p) (hd : d^2=1) :
    (vertical d hd).Vertical f p.A (center p).1 d := by
  refine ⟨h.range.1,div_neg_of_neg_of_pos (by norm_num) h.forward,fun x => ?_⟩
  rw [(axes hd _).1,(axes hd _).1,(axes hd _).2,h.y]
  linear_combination -d*x.1*x.2*hd

def speed (p : Params) (x : Plane) := S p x.2 * (p.field.eval x).2 / x.2^2

theorem speed_cont (p : Params) {x : Plane} (hx : 0<x.2) : ContinuousAt (speed p) x := by
  have hm : Continuous (fun x : Plane => (p.field.eval x).2) := by simp [Params.field_eval]; fun_prop
  exact (((FourCycles.Saddle.S_deriv p hx).continuousAt.comp continuousAt_snd).mul hm.continuousAt).div
    (continuousAt_snd.pow 2) (by positivity)

theorem speed_rate (hp : p.saddleRange) {x : ℝ → Plane} {k t : ℝ}
    (hz : HasDerivAt x (k • p.field.eval (x t)) t)
    (hy : 0<(x t).2) (hne : (x t).2 ≠ p.A) :
    HasDerivAt (speed p ∘ x) (k*p.h (x t).2*(speed p (x t)-W p (x t).2)) t := by
  have hx : HasDerivAt (fun y => (x y).1) (k*(p.field.eval (x t)).1) t := hz.fst
  have hv : HasDerivAt (fun y => (x y).2) (k*(p.field.eval (x t)).2) t := hz.snd
  have hD := ((hx.fun_mul hv).add_const (p.A/(1+2*p.q)))
  have hr := (((FourCycles.Saddle.S_deriv p hy).comp t hv).fun_mul hD).div (hv.pow 2) (pow_ne_zero 2 hy.ne')
  have hq := hp.2.2.2
  convert! hr using 1
  · ext s; simp [speed,Params.field_eval]
  simp only [Function.comp_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold speed W FourCycles.Saddle.Sd Params.h
  rw [p.R_expand hy.ne',Params.field_eval]
  unfold Params.t
  field_simp [hq,mul_comm p.q 2]
  unfold Params.k
  ring

theorem speed_prod (p : Params) (z : Plane) (h : 0<z.2) :
    speed p z*p.h z.2=(p.field.eval z).2*heightD p z.2 := by
  unfold speed Params.h heightD
  field_simp

end Chambers.Wheel.Hyperbola

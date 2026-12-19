import KeelGuard261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

open Fade.Route (direction walk_deriv begin_walk)
open ChamberKeel (dir)
theorem score_reg (h:Proper v):AnalyticAt ℝ limitScore v:=by
  have he:AnalyticAt ℝ valueS (finish v):=by rw [weak_finish h.1.zero h.well];exact smooth_score h.well
  exact he.comp (smooth_finish h.well)
def tangent (v:Site):Site:=((0,0),0,1,-v.2.1)
theorem tilt_deriv (v:Site):HasDerivAt (tilt v) (tangent v) 0:=by
  have he:tilt v=fun t=>line (tangent v) (v,t):=by ext <;>simp [line,tangent,tilt];ring
  rw [he];exact linear ..
def east (v:Site):=tangent v+vector (dir (decode v))
theorem along (h:Proper v) (t:ℝ):finish (lane v t)=v:=by
  have ha:=h.well.mode.1
  have hp:=(plus h.well).1
  have he:edge (lane v t)= -t:=by
    rw [edge,show (decode (lane v t)).A=(decode v).A from rfl,value,h.1.root,
       show weight (lane v t)=weight v from rfl,zero_add]
    field_simp
  rw [finish,he,add,add_neg_cancel,begin]
theorem moves (h:Proper v):0<fderiv ℝ marginA v (east v) ∧ 0<fderiv ℝ limitScore v (east v):=by
  let p:=decode v
  let L:=vector (dir p)
  have ha:0<p.A:=h.well.mode.1
  have ht:0<p.θ:=h.well.bound.1.2.2.2
  have hb:0<p.β:=h.1.bp
  have hm:= (smooth_margin h.well.mode).differentiableAt.hasFDerivAt
  have hs:= (score_reg h).differentiableAt.hasFDerivAt
  have h₁:fderiv ℝ marginA v L=p.A+weight v:=by
    have hd:=hm.comp_hasDerivAt_of_eq 0 (derivative v 0) (begin v).symm
    have he:marginA ∘ lane v=fun t=>marginA v+t*(p.A+weight v):=by ext t;exact value v t p.A
    rw [he] at hd
    simpa using hd.unique (((hasDerivAt_id' (0:ℝ)).mul_const (p.A+weight v)).const_add (marginA v))
  have h₂:fderiv ℝ limitScore v L=0:=by
    have hd:=hs.comp_hasDerivAt_of_eq 0 (derivative v 0) (begin v).symm
    have he:limitScore ∘ lane v=fun _=>valueS v:=by ext t;rw [comp_apply,limitScore,along h];rfl
    rw [he] at hd;exact hd.unique (hasDerivAt_const ..)
  have h₃:fderiv ℝ marginA v (tangent v)=0:=by
    have hd:=hm.comp_hasDerivAt_of_eq 0 (tilt_deriv v) (tilt₀ v).symm
    have he:marginA ∘ tilt v=fun _=>marginA v:=by
      ext t;change (decode (tilt v t)).R v.2.1=_
      rw [tilt_R,sub_self,zero_mul,add_zero];rfl
    rw [he] at hd;exact hd.unique (hasDerivAt_const ..)
  have h₄:0<fderiv ℝ limitScore v (tangent v):=by
    have hd:=hs.comp_hasDerivAt_of_eq 0 (tilt_deriv v) (tilt₀ v).symm
    have he:limitScore ∘ tilt v=fun t=>p.θ/(p.β-t)-p.f p.p:=by
      ext t;rw [comp_apply,limitScore,tilt_end,weak_finish h.1.zero h.well]
      have hu:(decode (tilt v t)).β=p.β-t:=by
        rw [Params.β,tilt_R,Params.β]
        change (p.R (-1)+(-1-p.A)*t)/(1+p.A)=p.R (-1)/(1+p.A)-t
        field_simp;ring
      unfold Fade.score;rw [hu];rfl
    rw [he] at hd
    have hh:=hd.unique (((hasDerivAt_const _ p.θ).fun_div ((hasDerivAt_id' (0:ℝ)).const_sub p.β) (by simpa using hb.ne')).sub_const (p.f p.p))
    rw [hh];simp only [zero_mul,sub_zero,mul_neg,mul_one,zero_sub,neg_neg];positivity
  change 0<fderiv ℝ marginA v (tangent v+L) ∧ 0<fderiv ℝ limitScore v (tangent v+L)
  rw [map_add,map_add,h₁,h₂,h₃,zero_add,add_zero]
  exact ⟨add_pos ha (plus h.well).1,h₄⟩
theorem fixed_score (h:Proper v) (t:ℝ):
    fderiv ℝ marginA v (direction v t)=0 ∧ fderiv ℝ limitScore v (direction v t)=0:=by
  let W:=Fade.Route.walk h.1 t
  have hd:= (smooth_margin h.well.mode).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv h.1 t) (begin_walk h.1 t).symm
  have hs:= (score_reg h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv h.1 t) (begin_walk h.1 t).symm
  have hm:∀ᶠ s in 𝓝 (0:ℝ),marginA (W s)=0 ∧ limitScore (W s)=0:=by
    filter_upwards [ChamberWeakPath.retains h.1 t] with s hh
    change ChamberWeakWall.Wall (decode (W s)) at hh
    refine ⟨hh.root,?_⟩
    unfold limitScore;rw [weak_finish hh.zero (show Proper (W s) from ⟨hh,h.2⟩).well,Fade.score,hh.cubic,mul_div_cancel_left₀ _ hh.bp.ne',sub_self]
  exact ⟨hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (hm.mono fun _ h=>h.1)),
    hs.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (hm.mono fun _ h=>h.2))⟩


end Chambers.Sct.Jump.Shoal.Keel

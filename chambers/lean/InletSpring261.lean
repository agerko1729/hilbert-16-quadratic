import InletCanopy261

/-! Increasing the outer reciprocal height at fixed
    upper-saddle trace shortens the return. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Chambers.Sct.Inlet.Hit (energy Y Q grad)
variable (a:Sheet)
def speedV:=a.q*(a.v-1)
def liftV (t r:ℝ):Steps:=(a.level (a.w+r),t-r*a.speedV)
def beam:Coeff:=![0,-a.speedV,a.speedV+a.q*(1-a.u)*(1-a.v),0,-a.q-a.speedV,a.q*a.u*a.v,0,0,0,0,0,0]
def highV:=a.v+a.q*(a.w+a.v-a.u-1)
def loadV (p:Plane):=Y p/(-2*gap a.w p)
def effort (t:ℝ) (p:Plane):=a.loadV p*(a.atTrace a.v t*Y p-gap a.v p*a.highV+a.roof p/(-gap a.w p))
theorem cliftV (t:ℝ):Continuous (a.liftV t):=by unfold liftV level;fun_prop
theorem startV (t:ℝ):a.liftV t 0=(a,t):=by simp [liftV,level,q,u,v,w]
theorem transferV (r:ℝ):(a.level (a.w+r)).atTrace a.v (t-r*a.speedV)=a.atTrace a.v t:=by
  simp only [level,atTrace,B,speedV,q,u,v,w];ring
theorem sweepV (r:ℝ):(a.level (a.w+r)).σ (t-r*a.speedV)=a.σ t-r*a.speedV:=by
  simp only [level,σ,B,q,u,v,w];ring
theorem runV (r:ℝ):HasDerivAt (out ∘ a.liftV t) a.beam r:=by
  have he:out ∘ a.liftV t=fun r=>a.F t+r • a.beam:=by
    funext r i;fin_cases i <;> simp [out,liftV,level,F,beam,B,C,Δ,q,u,v,w] <;>ring
  rw [he];simpa using ((hasDerivAt_id' r).smul_const a.beam).const_add (a.F t)
theorem dload {z:ℝ→Plane} (hz:HasDerivAt z (vel (a.F t) (z s)) s) (hw:gap a.w (z s)≠0):
    HasDerivAt (a.loadV ∘ z) (-Q (z s)/(2*(gap a.w (z s))^2)) s:=by
  have hy:HasDerivAt (fun u=>(z u).2) _ _:=hz.snd
  rw [a.transverse] at hy
  have hd:HasDerivAt (Y ∘ z) (Q (z s)) s:=hy.const_add 1
  have dg:HasDerivAt (gap a.w ∘ z) _ _:=(hd.const_mul a.w).const_sub 1
  refine (hd.div (dg.const_mul (-2)) (mul_ne_zero (by norm_num) hw)).congr_deriv ?_
  dsimp only [Function.comp_apply];field_simp;unfold gap Y;ring
set_option maxHeartbeats 1400000 in
theorem adjointV (p:Plane) (h:Y p≠0) (hw:gap a.w p≠0):
    grad (a.F t) p*a.loadV p+energy p*(-Q p/(2*(gap a.w p)^2))=
      tr (a.F t) p*(energy p*a.loadV p)+wedge (vel a.beam p) (vel (a.F t) p)+energy p*a.effort t p:=by
  unfold grad effort loadV energy wedge
  field_simp
  simp [Q,Y,F,vel,hom,beam,speedV,tr,highV,roof,rot,wall,gap,B,C,Δ,atTrace,q,u,v,w]
  ring
variable {a}
theorem Inner.lifts (h:a.Inner) (hv:a.Valid) (ht:0<a.atTrace a.v t) (hw:t^2≤4*a.Δ) (hx:Hit.Root (a.F t) x):
    ∃b,fderiv ℝ Hit.D (a.F t,x) (a.beam,b)<0:=by
  apply Hit.proof_down (ψ:=fun p=>energy p*a.loadV p) (P:=a.effort t) hx hw
  intro G hG hs p hp
  have hh:=h.roof hv hw hG hs p hp
  have hY:0<Y p:=a.high hG hs p hp
  have hu:=h.strip hG hs hp
  have hx:gap a.v p<0:=(h.gaps hu).2
  have hw:gap a.w p<0:=a.gapW hv h hu
  have hm:0<a.w+a.v-a.u-1:=by linarith only [hv.sorted.2.2,h.2.2]
  have he:0<a.highV:=add_pos (one_pos.trans h.2.2) (mul_pos hv.1.1 hm)
  have hg:0< -2*gap a.w p:=mul_pos_of_neg_of_neg (by norm_num) hw
  refine ⟨mul_pos (div_pos hY hg) (add_pos (sub_pos.mpr ((mul_neg_of_neg_of_pos hx he).trans (mul_pos ht hY)))
    (div_pos hh (neg_pos.mpr hw))),?_,?_⟩
  · have he:=hg.ne'
    have hn: -gap a.w p≠0:=neg_ne_zero.mpr hw.ne
    have hc:Continuous (gap a.w):=by unfold gap;fun_prop
    have hc':Continuous (gap a.v):=by unfold gap;fun_prop
    unfold effort loadV Sheet.roof Sheet.wall Y;fun_prop
  rintro z s rfl hz
  rw [←a.adjointV _ hY.ne' hw.ne]
  exact (Hit.dif hz hY.ne').fun_mul (a.dload hz hw.ne)
end Sheet
end Chambers.Sct.Inlet

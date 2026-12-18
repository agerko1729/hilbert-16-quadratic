import RichGradient261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich.Axis
open Chambers.Affine
variable {q:Point} {u:ℝ→Plane} {s:ℝ→ℝ}
structure Move (q:Point) (u:ℝ→Plane) (s:ℝ→ℝ) : Prop where
  rate : ∀t,HasDerivAt u (s t • vel q.f (u t)) t
  cont : Continuous s
  pos : ∀t,0<s t
  real : ∀t,vel q.f (u t)≠0
namespace Move
variable (h:Move q u s)
include h
theorem du : Continuous u := continuous_iff_continuousAt.mpr fun t=>(h.rate t).continuousAt
theorem dy (t:ℝ) : HasDerivAt (fun v=>(u v).2) (s t*(u t).1*(u t).2) t := by
  have ht:=h.rate t
  rw [q.rate,show s t • (q.law (u t),(u t).1*(u t).2)=(s t*q.law (u t),s t*(u t).1*(u t).2) by ext <;>simp [mul_assoc]] at ht
  exact ht.snd
theorem agree {t:ℝ} (ht:(u t).2≠0) (x:ℝ) : 0<(u t).2*(u x).2 := by
  let A:=fun w=>s w*(u w).1
  have hc:Continuous A:=h.cont.mul h.du.fst
  have he:=Barrier.linear_constant (u:=fun t=>(u t).2) hc h.dy t x
  apply pos_of_mul_pos_right _ (Barrier.scale_pos A x).le
  have hz:=mul_pos (Barrier.scale_pos A t) (sq_pos_of_ne_zero ht)
  linarith only [hz,congrArg (fun z:ℝ=>z*(u t).2) he]
theorem some : ∃t,(u t).1≠0 ∧ (u t).2≠1 := by
  by_contra! hn
  have hz:∀t,(u t).1=0:=by
    intro t;by_contra he
    have hh:(fun v=>(u v).2)=ᶠ[𝓝 t](fun _=>1):=
      (h.du.fst.continuousAt.eventually_ne he).mono fun v hv=>hn v hv
    have ha:=(h.dy t).unique ((hasDerivAt_const t 1).congr_of_eventuallyEq hh)
    rw [hn t he,mul_one] at ha
    exact mul_ne_zero (h.pos t).ne' he ha
  have hx:HasDerivAt (fun t=>(u t).1) (s 0*(vel q.f (u 0)).1) 0:=(h.rate 0).fst
  rw [funext hz] at hx
  have hv:=(mul_eq_zero.mp (hx.unique (hasDerivAt_const 0 0))).resolve_left (h.pos 0).ne'
  exact h.real 0 (Prod.ext hv (by simp [q.rate,hz]))
end Move
def Improves (u:ℝ→Plane) := ∃E:Plane→ℝ,Continuous E ∧ (∀p,p.2=0 → E p=0) ∧
  Monotone (E ∘ u) ∧ ∃t,0<deriv (E ∘ u) t
theorem Move.improves (h:Move q u s) {t:ℝ} (ht:(u t).2≠0) : Improves u := by
  obtain ⟨j,hj,he⟩:=h.some
  rcases lt_or_gt_of_ne ht with hl|hr
  · have hu(x:ℝ):(u x).2<0:=neg_of_mul_pos_right (h.agree ht x) hl.le
    obtain ⟨m,a,b,c,hw⟩:=q.damp.weights
    let E:=fun p=> -Dissipation.energy m a b c p
    let H:=fun v=>2*s v*((u v).2^2)^m*(q.B*(1-(u v).2))
    have hp(v:ℝ):0<H v:=mul_pos (mul_pos (mul_pos (by norm_num) (h.pos v))
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hu v).ne) _)) (mul_pos q.hb (by linarith only [hu v]))
    have hd(v:ℝ):HasDerivAt (E ∘ u) (H v*(u v).1^2) v:=by
      apply (hw.rate q.damp (h.rate v) (hu v).ne).neg.congr_deriv
      simp [H,Point.f];ring
    refine ⟨E,(Dissipation.continuous_energy hw.pos a b c).neg,fun p he=>?_,?_,j,?_⟩
    · simp [E,Dissipation.axis hw.pos he]
    · exact monotone_of_deriv_nonneg (fun v=>(hd v).differentiableAt) fun v=>(hd v).deriv.symm ▸ mul_nonneg (hp v).le (sq_nonneg _)
    rw [(hd j).deriv];exact mul_pos (hp j) (sq_pos_of_ne_zero hj)
  have hu(x:ℝ):0<(u x).2:=pos_of_mul_pos_right (h.agree ht x) hr.le
  have hd(v:ℝ):HasDerivAt (q.energy ∘ u) (s v*q.rise (u v)) v:=q.change (h.rate v) (hu v)
  refine ⟨q.energy,q.cue,q.axis,?_,j,?_⟩
  · exact monotone_of_deriv_nonneg (fun v=>(hd v).differentiableAt) fun v=>(hd v).deriv.symm ▸ mul_nonneg (h.pos v).le (q.weak (hu v))
  rw [(hd j).deriv];exact mul_pos (h.pos j) (q.strict (hu j) hj he)
end Chambers.Sct.Rich.Axis
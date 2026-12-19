import SkiesLineCharge261

/-! Reciprocal coordinates remain regular even on any
equatorial arc of the aligned example fields. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.LineBridge
open Chambers.Affine Chart Wheel
structure Model where
  h : ℝ
  d : ℝ
  c : ℝ
def Y (p : Space) := p.1.2
def mark : Plane := (0,1)
namespace Model
variable (z : Model)
def F : Coeff := rect z.h z.d (-z.h-z.c) 2 (-z.d) z.c 0
def rate (p : Space) := p.1.1-radial z.F p
def AxisSafe (a : ℝ) := ∀p,vel z.F p=0→p.2=0→det z.F p<0→p=(a,0)
variable {N : Network z.F} {p : Space} {c : ℝ}
theorem knot (h : z.AxisSafe c) (hp : p∈N.knots) (hy : Y p=0) : p=Lift.up (c,0) := by
  have hs := N.isSaddle hp
  change p.1.2=0 at hy
  rcases hs.2.2 with hd|hd
  · have he := h _ (finite_zero hd.1.ne' hs.2.1).2 (by simp [affine,hy]) hd.2
    rw [←he,Lift.up_affine hs.1 hd.1]
  have hv := hd.2
  simp [Chambers.turn,radial,hom,F,Chart.rect,hy,hd.1] at hv
  linarith only [hv,sq_nonneg (p.1.1^3)]
theorem cRate : Continuous z.rate := by unfold rate radial hom;fun_prop
theorem vRate {w : ℝ→Space} (e : Trajectory z.F w) (t:ℝ) :
    HasDerivAt (Y ∘ w) (z.rate (w t)*Y (w t)) t := by
  refine (e.Y t).congr_deriv ?_
  simp [Y,rate,compact,F,Chart.rect,hom];ring
theorem invariant (h : z.AxisSafe c) (hc : c≠0) : N.Invariant Y z.rate := by
  refine ⟨fun _ _ => (continuous_snd.comp continuous_fst).continuousAt,fun _ _ => z.cRate.continuousAt,
    fun _ _ _ e=>z.cRate.comp e.orbit.cont,fun _ _ _ e t=>z.vRate e.orbit t,?_⟩
  intro p hp hy
  have hm := z.knot h hp hy
  have hs := N.isSaddle hp
  have hw : 0<p.2 := by rw [hm];exact Wheel.up_pos _
  have he : radial z.F p=0 := neg_eq_zero.mp ((mul_eq_zero.mp (congrArg Prod.snd hs.2.1)).resolve_right hw.ne')
  have hh : affine p=(c,0) := by rw [hm,Lift.affine_up]
  rw [rate,he,sub_zero]
  intro ht;apply hc
  have hu := congrArg Prod.fst hh
  simpa [affine,ht] using hu.symm

theorem noaxis (h : z.AxisSafe c) (hh : N.Pivot mark) {a b : Space} {w : ℝ→Space}
    (e : N.Track a b w) (hy : ∀ t,Y (w t)=0) : False := by
  let X := fun p : Space => p.1.1
  have hc : Continuous X := continuous_fst.comp continuous_fst
  have hY : Continuous Y := continuous_snd.comp continuous_fst
  have hzero : Y ∘ w = fun _ => 0 := funext hy
  have ha : Y a = 0 := tendsto_nhds_unique ((hY.tendsto _).comp e.start) (by rw [hzero]; exact tendsto_const_nhds)
  have hb : Y b = 0 := tendsto_nhds_unique ((hY.tendsto _).comp e.stop) (by rw [hzero]; exact tendsto_const_nhds)
  have h₁ := z.knot h e.left ha
  have h₂ := z.knot h e.right hb
  have hv (t : ℝ) : 0 < (w t).2 ∧ 0 < (hom (z.F) (w t).1 (w t).2).1 := by
    have he := hh.angular e t
    have ht : (w t).1.2=0 := hy t
    have hs : Network.sense (z.F) mark = (1:ℝ) := by simp [Network.sense,F,Chart.rect,jac,mark]
    have hq : (hom (z.F) (w t).1 (w t).2).2=0 := by simp [hom,F,Chart.rect,ht]
    rw [hs] at he
    unfold wedge Sense.vector at he
    rw [hq] at he
    simp only [Prod.snd_sub,Prod.smul_snd,smul_eq_mul,mark,ht,mul_zero,zero_sub] at he
    have he' : 0 < (1:ℝ)^2*((w t).2*(hom (z.F) (w t).1 (w t).2).1) := by linarith only [he]
    have hv := pos_of_mul_pos_right he' (sq_nonneg _)
    have hw := (e.orbit.mem t).2
    exact ⟨hw.lt_of_ne' (left_ne_zero_of_mul hv.ne'),pos_of_mul_pos_right hv hw⟩
  have hm : StrictMono (X ∘ w) := by
    apply strictMono_of_deriv_pos
    intro t
    have he : (w t).1.2=0 := hy t
    have hu := (e.orbit.mem t).1
    rw [he] at hu
    change 0 < deriv (fun t => (w t).1.1) t
    rw [(e.orbit.X t).deriv,show (compact (z.F) (w t)).1.1 =
      (w t).2^2*(hom (z.F) (w t).1 (w t).2).1 by
        unfold compact radial; rw [he]
        linear_combination -(hom (z.F) (w t).1 (w t).2).1*hu]
    exact mul_pos (sq_pos_of_pos (hv t).1) (hv t).2
  have ha' := (hc.tendsto _).comp e.start
  have hb' := (hc.tendsto _).comp e.stop
  have he := ends_lt hm ha' hb'
  rw [h₁,h₂] at he
  exact he.false

theorem online (h : z.AxisSafe c) (hc : c≠0) {S:Set Space} (hs : Ribbon z.F mark S) : upper S := by
  obtain ⟨p,hp,t,ht,he⟩ := hs.ray (show ((0,1):Plane)≠0 by simp)
  have hv : 0<Y p := by
    have hh := congrArg Prod.snd he
    simp [Sense.vector,mark] at hh
    unfold Y;linarith only [hh,ht,(hs.mem hp).2]
  rcases hs with ⟨w,T,hw,_,rfl⟩|⟨N,hn,rfl⟩
  · obtain ⟨s,rfl⟩ := hp
    rintro _ ⟨u,rfl⟩
    let K := z.rate ∘ w
    have he := Barrier.linear_constant (z.cRate.comp hw.toTrajectory.cont) (z.vRate hw.toTrajectory) s u
    change 0<Y (w u)
    apply pos_of_mul_pos_right _ (Barrier.scale_pos K u).le
    change Barrier.scale K s*Y (w s)=Barrier.scale K u*Y (w u) at he
    rw [←he];exact mul_pos (Barrier.scale_pos K s) hv
  rcases (z.invariant h hc).sided (fun _ _ _ e=>z.noaxis h hn e) with he|he
  · exact he
  exact (hv.not_gt (he _ hp)).elim
end Model
end Chambers.Skies.Median.LineBridge
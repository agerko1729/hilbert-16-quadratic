import ReedAbove261

/-! Moving the horizontal constant upward
    increases both the loop displacement and
    the minimum in the opposite half-plane. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
def lane (v:Site) (t:ℝ):Site:=(v.1,v.2.1,v.2.2.1,v.2.2.2+t)
@[simp] theorem begin (v:Site):lane v 0=v:=by simp [lane]
theorem add (v:Site) (s t:ℝ):lane (lane v s) t=lane v (s+t):=by simp [lane,add_assoc]
theorem analytic (v:Site) (t:ℝ):AnalyticAt ℝ (lane v) t:=by unfold lane;apply ContDiffAt.analyticAt;fun_prop
theorem derivative (v:Site) (t:ℝ):HasDerivAt (lane v) B.2 t:=by
  exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id' t).const_add _)))
theorem value (v:Site) (t y:ℝ):(decode (lane v t)).R y=(decode v).R y+t:=by simp only [lane,decode,Params.R,Params.xNull];ring
theorem drier (h:Well (decode v)) (hx:0<x):Dry (lane v x):=by
  intro y hy
  rw [value];exact (add_pos_of_nonneg_of_pos (h.opposite _ hy) hx).ne'

theorem upper (k:Peak v a):∀ᶠ w in 𝓝 v,∀ z:Plane,0≤z.2 → vel (F w) z=0 → z≠a w → det (F w) z<0:=by
  obtain ⟨r,_,hr⟩:=Zeros.uniform_bound (leading_of_good_infinity (infinite_good k.well.mode))
  have hd:0<det (F v) (a v):=k.pos.trans_eq (Ascend.determinant ..)
  obtain ⟨b,hb⟩:=Zeros.branch_exists k.solve.self_of_nhds hd.ne'
  have ht:∀ᶠ w in 𝓝 v,∀ z∈Metric.closedBall (0:Plane) r,0≤z.2 → vel (F w) z=0 → z≠a w → det (F w) z<0:=by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z _
    have hc:ContinuousAt (fun p:Site×Plane=>(F p.1,p.2)) (v,z):=
      ((works k.q).comp (x:=(v,z)) (f:=Prod.fst) continuousAt_fst).prodMk continuousAt_snd
    by_cases hy:z.2<0
    · filter_upwards [continuousAt_snd.snd.eventually_lt_const hy] with p hp hz
      exact (hp.not_ge hz).elim
    by_cases he:vel (F v) z=0
    swap
    · have ha:Continuous (fun z:Coeff×Plane=>vel z.1 z.2):=by unfold vel hom;fun_prop
      filter_upwards [hc.eventually (ha.continuousAt.eventually_ne he)] with p hp _ he
      exact (hp he).elim
    by_cases hm:z=a v
    · subst z
      have hu:ContinuousAt (fun p:Site×Plane=>(F p.1,a p.1)) (v,a v):=
        ((works k.q).prodMk k.smooth.continuousAt).comp (f:=Prod.fst) (x:=(v,a v)) continuousAt_fst
      filter_upwards [hc.eventually hb.unique,hu.eventually hb.unique,continuousAt_fst.eventually k.solve] with p hp hq hf _ he hn
      exact (hn ((hp he).symm.trans (hq hf))).elim
    have hh:det (F v) z<0:=(Ascend.determinant ..).symm.trans_lt
      (others k.well.bound k.eval k.height k.pos _ (le_of_not_gt hy) hm ((Ascend.evalu ..).trans he))
    filter_upwards [hc.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const hh)] with p hp _ _ _ using hp
  filter_upwards [ht,(works k.q).eventually hr] with w ht hr z hy he using ht z (hr he) hy he

theorem sole (k:Peak v a):∀ᶠ w in 𝓝 v,Dry w → onlyAt (F w) (a w):=by
  have hd:0<det (F v) (a v):=k.pos.trans_eq (Ascend.determinant ..)
  filter_upwards [upper k,k.solve,range_near k.well.mode,
    ((works k.q).prodMk k.smooth.continuousAt).eventually (Zeros.det_continuous.continuousAt.eventually_const_lt hd)]
    with w hu hs hp hd he
  exact ⟨hs,hd,fun z hz=>hu _ (he.high hp hz).le hz⟩
end Chambers.Sct.Jump.Reed

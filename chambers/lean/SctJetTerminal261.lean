import SctJetKey261

/-! Any two regular openings sufficiently close
    to a flux-controlled collision are joined on
    the simple weak section. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
variable {P : Base} {f : Coeff} {r : ℝ}
def deeper := {Q : Base | 0<Q.b ∧ 0<Q.d}

theorem convex_deeper : Convex ℝ deeper := by
  have hc : Convex ℝ (Ioi (0:ℝ)):=convex_Ioi _
  intro x hx y hy a b ha hb he
  exact ⟨hc hx.1 hy.1 ha hb he,hc hx.2 hy.2 ha hb he⟩

theorem adheres.near (h : adheres P f) (hu : full P) (hr : ∀ᶠ Q in 𝓝 P,ready Q) :
    ∀ᶠ Q in 𝓝 P, opened Q → (cutLift Q).Chosen f := by
  have ht := (continuous_lock (key P) hu.1.ne').continuousAt.tendsto
  rw [lock_key] at ht
  obtain ⟨δ,hd,hδ⟩:=Metric.eventually_nhds_iff.mp (ht.eventually (hr.and (open_full.eventually_mem hu)))
  let S:=Metric.ball (key P) δ∩deeper
  have hS : IsPreconnected S:=((convex_ball ..).inter convex_deeper).isPreconnected
  have he (x) (hx : x∈S) : (cutLift (lock x)).Pure := by
    obtain ⟨ha,hb⟩:=hδ hx.1
    have hh : opened (lock x) := by unfold opened;rw [key_lock];exact hx.2
    have hp:=hh.valid hb
    exact ⟨hp,ha.2.2.2 _ rfl hp.loose,hb.2.2.2⟩
  have hc : ContinuousOn (cutLift ∘ lock) S := by
    intro x hx
    have h := (he x hx).1
    have hf : ContinuousAt RawBase.lift (lock x).1 := h.root.contLift
    exact ((hf.comp continuousAt_fst).comp (continuous_lock x h.gap.1.ne').continuousAt).continuousWithinAt
  have ht : ∀ᶠ Q in 𝓝 P, key Q ∈ Metric.ball (key P) δ:=
    (continuous_key P hu.1.ne').continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hd)
  obtain ⟨R,⟨hx,_,hc'⟩,hv⟩:=((mem_closure_iff_frequently.mp h).and_eventually ht).exists
  have hp {Q : Base} (hv : key Q ∈ Metric.ball (key P) δ) (hu : opened Q) : cutLift Q∈(cutLift ∘ lock) '' S :=
    ⟨key Q,⟨hv,hu⟩,by rw [comp_apply,lock_key]⟩
  filter_upwards [ht] with Q hQ hg
  apply hc'.wall (hS.image _ hc) _ (hp hv hx) (hp hQ hg)
  rintro _ ⟨t,ht,rfl⟩;exact (he _ ht).calm

theorem adheres.nudged (h : adheres P f) (hw : Wall P) (hu : full P) (hr : ∀ᶠ Q in 𝓝 P,ready Q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),ready (nudge P t t) ∧ (cutLift (nudge P t t)).Chosen f := by
  have hc : Continuous (fun t:ℝ=>nudge P t t) := by unfold nudge;fun_prop
  have ht:=hc.tendsto 0
  rw [nudge_zero] at ht
  filter_upwards [self_mem_nhdsWithin,(ht.eventually (hr.and (h.near hu hr))).filter_mono nhdsWithin_le_nhds] with t ht hv
  change 0<t at ht
  have hp:=hw.pass ht.le ht (fun e=>(ht.ne' e).elim) hv.1
  refine ⟨hv.1,hv.2 ((opened_iff (P:=nudge P t t) hu.1).mpr ⟨hp.1.1.gap,?_⟩)⟩
  have he:=hw.2.2.1
  unfold Base.cubic at he
  change P.z^3-(P.d+t)*P.z^2+(1+P.b-P.a)*P.z+(P.h-t-(P.d+t))<0
  linarith only [he,mul_pos ht (show 0<2+P.z^2 by positivity)]

theorem adheres.large (h : adheres P f) (hv : Large P r) (hc : P.cubic P.z=0)
    (hw : P.k=P.w) (hz : 0<P.z) : Base.negativeAccess f := by
  have ha:=h.nudged (hv.wall hc hz) ⟨hv.a,hz,hv.negative.2,hv.negative.1⟩ hv.near
  obtain ⟨_,ha,hh⟩:=(ha.and (hv.cool (f:=f) hc hw hz)).exists
  exact hh ha.2

theorem adheres.resonance (h : adheres P f) (hv : Far P r) (hc : P.cubic P.z=0)
    (hz : 0<P.z) (hd : P.d=0) : Base.negativeAccess f := by
  have he:=hv.near hd
  have hr:=he.self_of_nhds
  have hw : Wall P:=⟨zero_lt_one.trans hv.a,by rw [hv.h,hv.b];exact le_of_eq (by ring),hc,hz⟩
  have ha:=h.nudged hw ⟨hw.1,hz,hv.d,hr.2.2.1⟩ he
  obtain ⟨t,ht,hh,hc⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and ha).exists
  exact hw.pass_tail ht ht hh hd hc
end Chambers.Sct.Cut
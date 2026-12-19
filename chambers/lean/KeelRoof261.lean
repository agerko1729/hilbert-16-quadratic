import KeelRamp261
import ReedGuard261

/-! A fixed-pair supremum above the septic
    threshold can only be attained at a strong
    sink. Weak double and triple foci cannot
    be terminal for a blocked one-orbit side. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {d:Site}
theorem tends (v d:Site):Tendsto (fun t=>line d (v,t)) (𝓝[>] 0) (𝓝 v):=by
  simpa only [(line_move v d).home] using (linear v d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
theorem Settle.approach (h:Settle f v) (hf:Blocked f) (hd:Safety f a v d) (k:Peak v a) (ha:2<v.2.1):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Settle f (line d (v,t)):=by
  filter_upwards [hd.forward k ha hf] with t ht
  have hc:Continuous (fun w:Site=>line d (w,t)):=by unfold line;fun_prop
  apply (hc.tendsto v).frequently
  refine (h.and_eventually ht).mono ?_
  rintro w ⟨⟨hw,hj⟩,he⟩
  exact ⟨by simp [line,hw],he hj⟩

theorem Settle.value (h:Settle f v) (hf:Blocked f) (hs:ContinuousAt limitScore v):0≤limitScore v:=by
  by_contra! hn
  obtain ⟨w,⟨_,hw⟩,hh⟩:=(h.and_eventually (hs.eventually_lt_const hn)).exists
  exact hh.not_ge (hf.value hw)

theorem Roof.strong (h:Roof f u) (hi:v∈ridge f u) (ht:Fade.start v.1.1<v.2.1) (k:Peak v a):
    0<(decode v).α ∧ ∃ x,Inner a v x:=by
  rcases h.omen hi k with hz|hz
  swap;exact hz
  have hq:Fade.Quint v:=⟨hz.1,hz.2,(Fade.star k.well.mode.1 k.q).mpr ht⟩
  have hp:=Shoal.proper k.well k.excess hq
  obtain ⟨d,hm,hs,hc,hu⟩:=weak_dir hp
  have ha:2<v.2.1:=(Fade.above hp.2 hp.1.hi).trans ht
  have hr:Room v:=by
    unfold Room Inlet.Basin.mild Inlet.Basin.leave
    rw [hz.1]
    exact ⟨half_pos (mul_pos hp.1.apos hp.1.bp),mul_pos hp.1.apos (sub_pos.mpr k.excess)⟩
  have hh:limitScore v=0:=by rw [limitScore,weak_finish hz.1 k.well,hz.2]
  have hk:Safety f a v d:=⟨.inr hm,hu,hr,hc,shield_quint k h.toBlocked hq hm⟩
  have hl:=(h.settle hi).approach h.toBlocked hk k ha
  have hg:=score_reg hp
  have hu:∀ᶠ t in 𝓝[>] (0:ℝ),limitScore (line d (v,t))<0:=by
    have hd:=((line_move v d).lower hg ((speed hg).trans_lt hs))
    have ht:Tendsto (fun t:ℝ=>(v,t)) (𝓝[>] 0) (𝓝 (v,0)):=tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [ht.eventually hd,eventually_mem_nhdsWithin] with t ht hs
    exact (ht hs).trans_eq hh
  obtain ⟨t,hl,hu,hh⟩:=(hl.and (hu.and ((tends v d).eventually hg.eventually_analyticAt))).exists
  exact (hu.not_ge (hl.value h.toBlocked hh.continuousAt)).elim

end Chambers.Sct.Jump.Shoal.Keel
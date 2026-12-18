import ReedHeading261

/-! An upward-closed restriction on affine
    tilt preserves a pressure stop. Its compact
    supremum cannot satisfy the strict forward
    variation rule. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {L:ℝ→ℝ} {A:ℝ}
def board (f:Coeff) (u:Site) (A:ℝ) (L:ℝ→ℝ):={v | v∈zone f u ∧ A≤v.2.1 ∧ L v.2.1≤v.2.2.1}
structure Deck (f:Coeff) (u:Site) (A:ℝ) (L:ℝ→ℝ):Prop extends Roof f u where
  base:Fade.start u.1.1<A
  some:(board f u A L).Nonempty
  limited:∃ R:ℝ,∀ v∈board f u A L,v.2.1≤R
  smooth:∀ t≥A,ContinuousAt L t
namespace Deck
variable (h:Deck f u A L)
include h
theorem compact:IsCompact (closure (board f u A L)):=by
  obtain ⟨R,hr⟩:=h.limited
  obtain ⟨w,hw⟩:=h.some
  have hc:ContinuousOn L (Icc A R):=fun b hb=>(h.smooth b hb.1).continuousWithinAt
  obtain ⟨s,_,hs⟩:=isCompact_Icc.exists_isMinOn (show (Icc A R).Nonempty from ⟨_,hw.2.1,hr _ hw⟩) hc
  obtain ⟨M,hm⟩:=Params.coefficient_bound u.1.1 u.1.2 (L s)
  let K:={u.1} ×ˢ (Icc (-M) M ×ˢ (Icc (-M) M ×ˢ Icc (-M) M))
  have hK:IsCompact K:=isCompact_singleton.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro z hz
  have hb: L s≤z.2.2.1:=(hs ⟨hz.2.1,hr z hz⟩).trans hz.2.2
  obtain ⟨ha,he,hj⟩:=hm (decode z) (h.toRoof.pressure hz.1).1 (congrArg Prod.fst hz.1.1.symm) (congrArg Prod.snd hz.1.1.symm) hb
  exact ⟨hz.1.1.symm,abs_le.mp ha,abs_le.mp he,abs_le.mp hj⟩

theorem obstructed:∃ (v:Site) (a:Site→Plane) (x:ℝ),Below f u v ∧ A≤v.2.1 ∧ L v.2.1≤v.2.2.1 ∧
    Peak v a ∧ 0<(decode v).α ∧ Inner a v x ∧ ¬Restricts v L:=by
  obtain ⟨v,hv,hmax⟩:=h.compact.exists_isMaxOn (h.some.mono subset_closure)
    (show ContinuousOn (fun v:Site=>v.2.1) _ from continuous_snd.fst.continuousOn)
  have hh:=mem_closure_iff_frequently.mp hv
  have hi:Below f u v:=hh.mono fun _ h=>⟨h.1,hmax (subset_closure h)⟩
  have hz:A≤v.2.1:=by
    obtain ⟨w,hw⟩:=h.some
    exact hw.2.1.trans (hmax (subset_closure hw))
  have hL(w:Site)(hw:A≤w.2.1):ContinuousAt (fun v:Site=>L v.2.1) w:=
    (h.smooth _ hw).comp (f:=fun v:Site=>v.2.1) (x:=w) continuousAt_snd.fst
  have hb:L v.2.1≤v.2.2.1:=by
    by_contra! hn
    obtain ⟨w,hw,he⟩:=(hh.and_eventually (continuousAt_snd.snd.fst.eventually_lt (hL v hz) hn)).exists
    exact he.not_ge hw.2.2
  have he:=(h.toRoof.skeleton hi.ridge).1
  have ht:Fade.start v.1.1<v.2.1:=by rw [←he];exact h.base.trans_le hz
  obtain ⟨a,k⟩:=peak (h.toRoof.well hi.ridge) (h.toRoof.excess hi.ridge)
  obtain ⟨ha,x,hx⟩:=h.toRoof.strong hi ht k
  refine ⟨v,a,x,hi,hz,hb,k,ha,hx,fun hs=>?_⟩
  obtain ⟨X,hA,hpass,hset⟩:=h.toRoof.rise hi ht k ha hx hs
  obtain ⟨t,ht,hb,hh⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and (hpass.and hset)).exists
  let s:=walk v X t
  have hg:v.2.1<s.2.1:=lt_add_of_pos_right _ (mul_pos ht hA)
  have hr:L s.2.1<s.2.2.1:=hb
  obtain ⟨w,⟨hw,hk⟩,hg,hr⟩:=(hh.and_eventually ((continuousAt_snd.fst.eventually_const_lt hg).and
    ((hL s (hz.trans hg.le)).eventually_lt continuousAt_snd.snd.fst hr))).exists
  obtain ⟨b,hb,hb',hd,hc⟩:=h.toRoof.toBlocked.ever hk.1 hk.2
  have hv':b∈board f u A L:=by
    refine ⟨⟨?_,hc⟩,?_⟩
    · rw [hb,hw];simpa [walk,vector] using he
    rw [hb'];exact ⟨hz.trans hg.le,(hr.trans hd).le⟩
  exact (hg.trans_eq hb'.symm).not_ge (hmax (subset_closure hv'))
end Deck
end Chambers.Sct.Jump.Reed

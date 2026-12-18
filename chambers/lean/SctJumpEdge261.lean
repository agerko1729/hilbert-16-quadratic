import SctJumpBox261

/-! At a least value of A the only events
    requiring further analysis are a circuit
    or a nonhyperbolic equilibrium. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
variable {u v : Site} {f : Coeff}
theorem height (h : (decode v).indefinite) (m : Plane) (hm : vel (F v) m=0) : m.2≠0:=by
  have hh:=congrArg Prod.snd ((Ascend.evalu ..).trans hm)
  have ha:=h.1
  have hb:=h.2.2.1
  have hc : (decode v).A/(1+2*(decode v).q)≠0:=by positivity
  rw [FourCycles.Params.field_eval] at hh
  intro e
  apply hc
  simpa only [Prod.snd_zero,e,mul_zero,zero_add,add_zero] using hh

namespace Bed
variable (h : Bed f u) (hv : v∈shell f u)
include h hv
theorem simple (hs : SimpleZeros (F v)) : ∃ m,0<m.2 ∧ onlyAt (F v) m ∧ tr (F v) m≤0:=by
  have hi:=h.upper hv
  have hl:=leading_of_good_infinity (infinite_good hi)
  let k:=F v
  obtain ⟨b,hb,hbij⟩:=Zeros.exists_bijections hl hs
  have hf : ∀ᶠ g in 𝓝 k,∀ p∈zeros k,
      (0<det k p ↔ 0<det g (b p g)) ∧ ((0<(b p g).2 → 0<p.2) ∧ (tr g (b p g)<0 → tr k p≤0)):=by
    apply (Zeros.finite hl hs).eventually_all.mpr
    intro p hp
    have hx:=(hb p hp).continuous.tendsto
    rw [(hb p hp).start] at hx
    have hc:=tendsto_id.prodMk_nhds hx
    have hd:= (Zeros.det_continuous.tendsto (k,p)).comp hc
    have ht:= (Zeros.tr_continuous.tendsto (k,p)).comp hc
    have hh : ∀ᶠ g in 𝓝 k,0<det k p ↔ 0<det g (b p g):=by
      rcases lt_or_gt_of_ne (hs p hp) with he|he
      · exact (hd.eventually_lt_const he).mono fun _ ht=>iff_of_false he.not_gt ht.not_gt
      exact (hd.eventually_const_lt he).mono fun _ ht=>iff_of_true he ht
    have hy : ∀ᶠ g in 𝓝 k,0<(b p g).2 → 0<p.2:=by
      rcases lt_or_gt_of_ne (height hi p hp) with he|he
      · exact (hx.snd_nhds.eventually_lt_const he).mono fun _ ht hp=>(ht.not_gt hp).elim
      exact Eventually.of_forall fun _ _=>he
    have hz : ∀ᶠ g in 𝓝 k,tr g (b p g)<0 → tr k p≤0:=by
      rcases le_or_gt (tr k p) 0 with he|he
      · exact Eventually.of_forall fun _ _=>he
      exact (ht.eventually_const_lt he).mono fun _ ht hp=>(ht.not_gt hp).elim
    exact hh.and (hy.and hz)
  have hc:=works (v:=v) hi.2.2.1
  obtain ⟨w,hw,hg,hb⟩:=((mem_closure_iff_frequently.mp hv).and_eventually (hc.eventually (hf.and hbij))).exists
  obtain ⟨m,hy,hm⟩:=hw.2.2.1.2
  obtain ⟨n,hn,rfl⟩:=hb.2.2 hm.1.1
  refine ⟨n,(hg n hn).2.1 hy,⟨hn,(hg n hn).1.mpr hm.1.2.1,?_⟩,(hg n hn).2.2 hm.2⟩
  intro p hp he
  have hne:b p (F w)≠b n (F w):=fun e=>he (hb.2.1 hp hn e)
  have ht:=hm.1.2.2 _ (hb.1 hp) hne
  exact (le_of_not_gt fun h=>ht.not_gt ((hg p hp).1.mp h)).lt_of_ne (hs p hp)
theorem finite_place (hh : ¬badFinite (F v)) : Place v:=by
  have hs : SimpleZeros (F v):=fun p hp he=>hh ⟨p,hp,.inl he⟩
  obtain ⟨m,hy,hm,ht⟩:=h.simple hv hs
  exact ⟨h.upper hv,m,hy,hm,ht.lt_of_ne (fun he=>hh ⟨_,hm.1,.inr ⟨hm.2.1,he⟩⟩)⟩

theorem smaller (hp : Place v) (hc : ¬circuit (F v)) : ∃ w∈room f u,w.2.1<v.2.1:=by
  obtain ⟨a,ha⟩:=hp.make hc
  obtain ⟨he,he',_⟩:=h.skeleton hv
  let d:Site:=(0,-1,0,0)
  obtain ⟨c,hc⟩:=ha.steer_pair (h.fixed.other he) (closes hv) h.two d
  let P (t:ℝ):=v+t • (d+c • B.2)
  have ht : Tendsto P (𝓝[>] 0) (𝓝 v):=by
    have hh : Continuous P:=by unfold P;fun_prop
    simpa [P] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,hpos,hj,hp⟩:=(eventually_mem_nhdsWithin.and (hc.and (ht.eventually ha.stable))).exists
  have hh : (P t).1=v.1 ∧ (P t).2.2.1=v.2.2.1 ∧ (P t).2.1=v.2.1-t:=by simp [P,d,B,sub_eq_add_neg]
  exact ⟨P t,⟨he.trans hh.1.symm,he'.trans_eq hh.2.1.symm,hp.place,hj⟩,hh.2.2.trans_lt (sub_lt_self _ hpos)⟩
omit hv in
theorem falls : ∃ v∈shell f u, badFinite (F v) ∨ circuit (F v):=by
  obtain ⟨v,hv,hm⟩:=h.compact.exists_isMinOn ⟨u,subset_closure h.entry⟩
    (show ContinuousOn (fun w:Site=>w.2.1) _ from continuous_snd.fst.continuousOn)
  refine ⟨v,hv,?_⟩
  by_contra! hn
  obtain ⟨w,hw,he⟩:=h.smaller hv (h.finite_place hv hn.1) hn.2
  exact he.not_ge (hm (subset_closure hw))
end Bed
def Edge (f : Coeff) := ∃ u v,Bed f u ∧ v∈shell f u ∧ (badFinite (F v) ∨ circuit (F v))
theorem pair_edge (h : f∈PairModel) : Edge f:=by
  obtain ⟨u,hu⟩:=model_bed h
  obtain ⟨v,hv,hg⟩:=hu.falls
  exact ⟨u,v,hu,hv,hg⟩
def EdgeJoins:=∀ f h,Edge f → Edge h → JoinedIn U f h
theorem EdgeJoins.pairs (h : EdgeJoins) : PairsJoin:=fun f hf g hg=>h _ _ (pair_edge hf) (pair_edge hg)
end Chambers.Sct.Jump

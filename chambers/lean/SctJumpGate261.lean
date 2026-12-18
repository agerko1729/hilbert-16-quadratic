import SctJumpFree261

/-! At fixed q, C an occupied two-orbit
    chamber descends to zero trace or a circuit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
variable {u v : Site} {f g : Coeff}
namespace Bed
variable (h : Bed f u) (hv : v∈shell f u)
include h hv
theorem opening (ha : 0<(decode v).α) (hc : ¬circuit (F v)) :
    ∀ᶠ δ in 𝓝 (0:ℝ),∀ᶠ t in 𝓝[>] (0:ℝ),v+t • step δ∈room f u:=by
  obtain ⟨a,hp⟩:=peak (h.well hv) (h.excess hv)
  obtain ⟨x,hk⟩:=h.arrives hv hp ha hc
  obtain ⟨l,r,hx,hb⟩:=hk.ends
  obtain ⟨he,he',_⟩:=h.skeleton hv
  filter_upwards [hk.permits (h.fixed.other he) hx,escape_near hp.well.mode] with δ ho hd
  have hj:=hk.push h hv hc hx hb ho hd
  let P (t:ℝ):=v+t • step δ
  have ht : Tendsto P (𝓝[>] 0) (𝓝 v):=by
    have hh : Continuous P:=by unfold P;fun_prop
    simpa [P] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun t:ℝ=>(v,t)) (𝓝[>] 0) (𝓝 (v,0)):=tendsto_const_nhds.prodMk_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_mem_nhdsWithin,hj,ht.eventually (hp.stable ha hc),hs.eventually hd] with t ht hj hf hd
  have hh : (P t).1=v.1 ∧ (P t).2.2.1=v.2.2.1:=by simp [P,step]
  exact ⟨he.trans hh.1.symm,he'.trans_eq hh.2.symm,(hf (hd hp.well.opposite ht)).place,hj⟩

theorem share {w:Site} (hg : Bed g w) (hw : v∈shell g w)
    (ha : 0<(decode v).α) (hc : ¬circuit (F v)) : JoinedIn U f g:=by
  obtain ⟨_,hf,hg⟩:=((h.opening hv ha hc).self_of_nhds.and (hg.opening hw ha hc).self_of_nhds).exists
  exact hf.2.2.2.trans hg.2.2.2.symm

theorem decrease (ha : 0<(decode v).α) (hc : ¬circuit (F v)) : ∃ w∈room f u,w.2.1<v.2.1:=by
  have hh:=h.opening hv ha hc
  obtain ⟨δ,hδ,hj⟩:=((show ∀ᶠ δ in 𝓝[>] (0:ℝ),0<δ from eventually_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨t,ht,hp⟩:=(eventually_mem_nhdsWithin.and hj).exists
  refine ⟨_,hp,?_⟩
  change v.2.1+t*(-δ)<v.2.1
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht (neg_neg_of_pos hδ))

theorem stop (hm : IsMinOn (fun w:Site=>w.2.1) (shell f u) v) : (decode v).α=0 ∨ circuit (F v):=by
  by_contra! hn
  have ha:=lt_of_le_of_ne (h.well hv).bound.2.2.1 hn.1.symm
  obtain ⟨w,hw,he⟩:=h.decrease hv ha hn.2
  exact he.not_ge (hm (subset_closure hw))
omit hv in
theorem lower_exit : ∃ v∈shell f u,(decode v).α=0 ∨ circuit (F v):=by
  obtain ⟨v,hv,hm⟩:=h.compact.exists_isMinOn ⟨u,subset_closure h.entry⟩
    (show ContinuousOn (fun w:Site=>w.2.1) _ from continuous_snd.fst.continuousOn)
  exact ⟨v,hv,h.stop hv hm⟩
end Bed
def Gate (f : Coeff) := ∃ u v,Bed f u ∧ v∈shell f u ∧ ((decode v).α=0 ∨ circuit (F v))
theorem pair_gate (h : f∈PairModel) : Gate f:=by
  obtain ⟨u,hu⟩:=model_bed h
  obtain ⟨v,hv,hg⟩:=hu.lower_exit
  exact ⟨u,v,hu,hv,hg⟩
def GateJoins:=∀ f h,Gate f → Gate h → JoinedIn U f h
theorem GateJoins.pairs (h : GateJoins) : PairsJoin:=fun _ hf _ hg=>h _ _ (pair_gate hf) (pair_gate hg)
end Chambers.Sct.Jump

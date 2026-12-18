import CoveRelease261

/-! Return from a thickened split path to the wall by
    closure, including simultaneous active saddle loops. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open Fade (tower axis is_tower Domain)
variable {f:Coeff} {b:Plane} {P:ℝ→Plane} {x y:ℝ}

theorem along {Q:ℝ→Space} {T:ℝ} (hT:0<T)
    (hp:∀ t∈Ioc 0 T,ContinuousAt Q t ∧ Clean (tower (Q t)))
    (h:∀ᶠ t in 𝓝[>] (0:ℝ),Label f (tower (Q t))):Label f (tower (Q T)):=by
  obtain ⟨x,hx,hl⟩:=((show ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 T from Ioo_mem_nhdsGT hT).and h).exists
  let S:Set ℝ:={t | t∈Icc x T ∧ Label f (tower (Q t))}
  have hs:S⊆Icc x T:=fun _ h=>h.1
  have hc:IsClosed S:=by
    apply isClosed_of_closure_subset
    intro t ht
    have ht' :=closure_minimal hs isClosed_Icc ht
    obtain ⟨ha,hb⟩:=hp _ ⟨hx.1.trans_le ht'.1,ht'.2⟩
    have hd:Domain (Q t):=hb.1.domain
    exact ⟨ht',Label.limit (P:=tower ∘ Q) (y:=t) (hd.smooth.continuousAt.comp ha) ((mem_closure_iff_frequently.mp ht).mono fun _ h=>h.2)⟩
  obtain ⟨t,ht,he⟩:=(isCompact_Icc.of_isClosed_subset hc hs).exists_isMaxOn ⟨x,⟨le_rfl,hx.2.le⟩,hl⟩ continuous_id.continuousOn
  rcases ht.1.2.eq_or_lt with rfl|hd
  · exact ht.2
  obtain ⟨ha,hb⟩:=hp _ ⟨hx.1.trans_le ht.1.1,ht.1.2⟩
  obtain ⟨t',ht',hh⟩:=((show ∀ᶠ t' in 𝓝[>] t,t'∈Ioo t T from Ioo_mem_nhdsGT hd).and
    ((ha.eventually (Label.near hb ht.2)).filter_mono nhdsWithin_le_nhds)).exists
  exact (ht'.1.not_ge (he ⟨⟨ht.1.1.trans ht'.1.le,ht'.2.le⟩,hh⟩)).elim

theorem Current.advance (g:Current b P) (h:Label f (map b)):∀ᶠ t in 𝓝[>] (0:ℝ),Label f (map (P t)):=by
  obtain ⟨T,hT,he⟩:=Ascend.Motion.duration g.region
  filter_upwards [Ioo_mem_nhdsGT hT,g.back.filter_mono nhdsWithin_le_nhds] with t ht hb
  have ha:∀ᶠ x in 𝓝[>] (0:ℝ),Label f (send P (x,t)):=by
    filter_upwards [eventually_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
      g.launch.1.filter_mono nhdsWithin_le_nhds] with x hx hr hv
    apply along (Q:=splash P x) ht.1 _ (h.advance g.chart.proper (hv hx))
    intro u hu
    obtain ⟨hc,_,hk⟩:=hr _ ⟨hu.1.le,hu.2.trans ht.2.le⟩
    exact ⟨hc.comp (f:=fun z:ℝ=>(x,z)) (x:=u) (continuousAt_const.prodMk continuousAt_id),hk hx hu.1⟩
  have hc:ContinuousAt (fun x:ℝ=>send P (x,t)) 0:=
    (he.self_of_nhds _ ⟨ht.1.le,ht.2.le⟩).2.1.comp (f:=fun z:ℝ=>(z,t)) (x:=0) (continuousAt_id.prodMk continuousAt_const)
  change _=map (P t) at hb
  rw [←hb]
  exact Label.limit (P:=fun x:ℝ=>send P (x,t)) (y:=0) hc (ha.frequently.filter_mono nhdsWithin_le_nhds)
theorem Current.unique {k:Coeff} (g:Current b P) (h:Label f (map b)) (l:Label k (map b)):JoinedIn Chambers.U f k:=by
  obtain ⟨T,hT,he⟩:=Ascend.Motion.duration g.region
  obtain ⟨x,hx,hc,hh⟩:=((show ∀ᶠ x in 𝓝[>] (0:ℝ),0<x from eventually_mem_nhdsWithin).and
    ((g.launch.1.and he).filter_mono nhdsWithin_le_nhds)).exists
  have ht:=hc hx
  obtain ⟨t,ht,h₁,h₂⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 T from Ioo_mem_nhdsGT hT).and
    ((h.advance g.chart.proper ht).and (l.advance g.chart.proper ht))).exists
  exact Label.unique ((hh _ ⟨ht.1.le,ht.2.le⟩).2.2 hx ht.1) h₁ h₂

end Chambers.Sct.Jump.Shoal.Cove

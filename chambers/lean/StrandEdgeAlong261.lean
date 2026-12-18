import StrandEdgeTop261

/-! Any two endpoint layers overlap along a
    continuous arc in the weak-focus surface. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
theorem Label.along {P:ℝ→Space} (hp:∀ t∈Icc 0 1,ContinuousAt P t ∧ Clean (tower (P t)))
    (h:Label f (tower (P 0))):Label f (tower (P 1)):=by
  let S:Set ℝ:={t | t∈Icc 0 1 ∧ Label f (tower (P t))}
  have hs:S⊆Icc 0 1:=fun _ h=>h.1
  have hc:IsClosed S:=by
    apply isClosed_of_closure_subset
    intro t ht
    have ht' :=closure_minimal hs isClosed_Icc ht
    obtain ⟨ha,hb⟩:=hp _ ht'
    have hd:Domain (P t):=hb.1.domain
    exact ⟨ht',Label.limit (P:=tower ∘ P) (y:=t) (hd.smooth.continuousAt.comp ha) ((mem_closure_iff_frequently.mp ht).mono fun _ h=>h.2)⟩
  obtain ⟨t,ht,he⟩:=(isCompact_Icc.of_isClosed_subset hc hs).exists_isMaxOn ⟨0,⟨le_rfl,zero_le_one⟩,h⟩ continuous_id.continuousOn
  rcases ht.1.2.eq_or_lt with rfl|hd
  · exact ht.2
  obtain ⟨ha,hb⟩:=hp _ ht.1
  obtain ⟨t',ht',hh⟩:=((show ∀ᶠ t' in 𝓝[>] t,t'∈Ioo t 1 from Ioo_mem_nhdsGT hd).and
    ((ha.eventually (Label.near hb ht.2)).filter_mono nhdsWithin_le_nhds)).exists
  exact (ht'.1.not_ge (he ⟨⟨ht.1.1.trans ht'.1.le,ht'.2.le⟩,hh⟩)).elim

namespace Edge
variable {q Q a b C δ:ℝ}
def link (q Q t:ℝ):=(1-t)*q+t*Q
@[simp] theorem link0:link q Q 0=q:=by simp [link]
@[simp] theorem link1:link q Q 1=Q:=by simp [link]
theorem span {t:ℝ} (ht:t∈Icc 0 1) (h:q∈Ioo a b) (h':Q∈Ioo a b):link q Q t∈Ioo a b:=
  convex_Ioo a b h h' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
theorem bot {t:ℝ} (ht:t∈Icc 0 1) (h:C≤q) (h':C≤Q):C≤link q Q t:=
  convex_Ici C h h' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
theorem stripe (hq:q∈Ioo 0 (1/3)) (hQ:Q∈Ioo 0 (1/3)) (hC:0<C):
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ t∈Icc (0:ℝ) 1,∀ y≥C,Clean (tower ((link q Q t,y),lim (link q Q t)-δ)):=by
  have ho:∀ᶠ δ in 𝓝 (0:ℝ),∀ t∈Icc (0:ℝ) 1,0<δ → ∀ y≥C,Clean (tower ((link q Q t,y),lim (link q Q t)-δ)):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    let k:=link q Q t
    have hk:k∈Ioo 0 (1/3):=span ht hq hQ
    obtain ⟨d,u,ε,he,hr,hh⟩:=band hk.1 hk.2 hC
    have hc:ContinuousAt (fun w:Plane=>link q Q w.2) (0,t):=by unfold link;fun_prop
    have hpos:=hk.1
    have hi:ContinuousAt (fun q=>lim q-start q) k:=by unfold lim start;fun_prop (disch:=positivity)
    filter_upwards [continuousAt_fst.eventually_lt_const hr,
      hc.eventually_mem (Ioo_mem_nhds he.1 he.2),hc.eventually_mem (Ioo_mem_nhds hk.1 hk.2),
      continuousAt_fst.eventually_lt (hi.comp (f:=fun w:Plane=>link q Q w.2) (x:=(0,t)) hc) (sub_pos.mpr (enough hk.1 hk.2))] with w hw hq hQ ha hd y hy
    have hz:Domain ((link q Q w.2,y),lim (link q Q w.2)-w.1):=
      ⟨hQ.1,hQ.2,hC.trans_le hy,lt_sub_comm.mp ha,sub_lt_self _ hd⟩
    exact hh _ hz hq hy (by simpa using hw)
  filter_upwards [ho.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with δ hd hpos t ht using hd t ht hpos
end Edge
end Chambers.Sct.Jump.Fade

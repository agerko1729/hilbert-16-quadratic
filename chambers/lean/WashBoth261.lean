import WashReach261
import RockSimple261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Wheel.Wash
open Chambers.Affine
variable {f g:Coeff} {K:Set Plane} {x:ℝ→Plane} {v p:Plane} {t a b:ℝ}
open FourCycles Confinement
variable {F:FourCycles.Field} {m:Plane} {y:ℝ}
theorem Bay.both (h:Bay F m K) (ht:F.trace m<0) (hy:0<y)
    (hk:peg y∈inner K) (hd:0<Confinement.delta F m y):
    ∃l r,Rock.Switch F m l y ∧ Rock.Switch F m y r:=by
  obtain ⟨b,hb,hu,hb'⟩:=h.bound hy hk
  have ha:=FourCycles.Confinement.sink_sign (show F.attractingFocus m from ⟨h.good,ht⟩)
  obtain ⟨a,ha,h⟩:=((ha.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hy)).exists
  refine ⟨a,b,⟨h.2,fun t ht=>hb' t ⟨h.1.trans_le ht.1,ht.2.trans hb.le⟩,
    mul_neg_of_neg_of_pos (ha (hb' a ⟨h.1,(h.2.trans hb).le⟩)) hd⟩,
    hb,fun t ht=>hb' t ⟨hy.trans_le ht.1,ht.2⟩,mul_neg_of_pos_of_neg hd hu⟩
theorem image_inner (M:Matrix2) (hd:Affine.determinant M≠0):
    act M p∈inner (act M '' K) ↔ p∈inner K:=by
  have hm:Injective (act M):=by
    intro p q he
    simpa only [inv_act M _ hd] using congrArg (act (inv M)) he
  constructor
  · intro h r hr hp
    exact h r hr ⟨_,hp,act_scale ..⟩
  rintro h r hr ⟨u,hu,he⟩
  exact h r hr ((hm (he.trans (act_scale ..).symm)) ▸ hu)
theorem image_rim (M:Matrix2) (hd:Affine.determinant M≠0) (h:p∈rim K):act M p∈rim (act M '' K):=by
  refine ⟨mem_image_of_mem _ h.1,fun t ht=>?_⟩
  rw [←act_scale]
  exact inner_ne ((image_inner M hd).mpr (rim_inner h ht))
theorem carry (h:Guard f K) (hc:ContinuousOn x (Icc a b)) (ha:x a∈inner K) (hab:a≤b)
    (hn:∀t∈Ioc a b,x t∉rim K):x b∈inner K:=by
  by_contra hh
  let S:= Icc a b ∩ x ⁻¹' (inner K)ᶜ
  have hk:IsCompact S:=isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (inner_open h.finiteSize.isClosed).isClosed_compl) inter_subset_left
  obtain ⟨r,⟨hr,hr'⟩,hm⟩:=hk.exists_isLeast ⟨b,⟨hab,le_rfl⟩,hh⟩
  have hp:=hr.1.lt_of_ne (fun he=>hr' (he ▸ ha))
  have hu:∀ᶠ u in 𝓝[<] r,x u∈inner K:=by
    filter_upwards [Ioo_mem_nhdsLT hp] with u hu
    by_contra! hh
    exact hu.2.not_ge (hm ⟨⟨hu.1.le,hu.2.le.trans hr.2⟩,hh⟩)
  have hd:Tendsto x (𝓝[<] r) (𝓝 (x r)):=
    (hc r hr).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hp) (fun _ hz=>⟨hz.1.le,hz.2.le.trans hr.2⟩))))
  have hv:=isClosed_closure.mem_of_tendsto hd (hu.mono fun _ h=>subset_closure h)
  exact hn _ ⟨hp,hr.2⟩ ((h.closure_cases hv).resolve_left hr')
end Chambers.Wheel.Wash
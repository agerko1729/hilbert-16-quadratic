import StrandBound261
import SctJumpGate261

/-! Choose a compact parameter slab whose floor
    is inactive at every potential loop minimizer. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

variable {f:Coeff} {u v:Site}
structure Floor (f:Coeff) (u v:Site) : Prop where
  bed:Bed f u
  shell':v∈shell f u
  low:IsMinOn (fun w:Site=>w.2.1) (shell f u) v
  free:circuit (F v) → u.2.2.1<v.2.2.1

theorem floor (h:Bed f u):∃ a b,Floor f a b:=by
  obtain ⟨z,hz⟩:=h.entry
  let N:=max 3 z.2.1
  have hn:2<N:=lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have hp:=h.upper (subset_closure hz)
  obtain ⟨E,hE⟩:=Wing.uniform (q:=z.1.1) (C:=z.1.2) hp.2.2.1 (h.fixed.other hz.1).1 hp.2.1 hn
  let w:Site:=(z.1,z.2.1,min E z.2.2.1,z.2.2.2)
  have hr:z∈room f w:=⟨rfl,min_le_right ..,hz.2.2⟩
  have hk:Bed f w:=⟨h.fixed.other hz.1,⟨_,hr⟩,h.two⟩
  obtain ⟨v,hv,hm⟩:=hk.compact.exists_isMinOn hk.present
    (show ContinuousOn (fun v:Site=>v.2.1) _ from continuous_snd.fst.continuousOn)
  refine ⟨w,v,hk,hv,hm,fun hh=>(min_le_left ..).trans_lt ?_⟩
  exact hE v (hk.skeleton hv).1.symm (hk.well hv) ((hm (subset_closure hr)).trans (le_max_right ..)) hh

theorem Floor.contradiction {d:Site} {a:Site→Plane} {x l r:ℝ} {S:Set Site}
    (h:Floor f u v) (hk:Spread f u a v x) (hx:x∈Ioo l r) (hb:Burst a v l r)
    (hi:circuit (F v)) (hf:d.1=0) (hl:d.2.1<0) (ht:SidePush f u a v x S d)
    (hd:Opens a v d x l r) (he:Frees v d):False:=by
  have hp:=hk.route h.bed h.shell' ht hx hb hd he
  let g(t:ℝ):=v+t • d
  have hs : Tendsto g (𝓝[>] 0) (𝓝 v):=by
    have hh : Continuous g:=by unfold g;fun_prop
    simpa [g] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  have hq:Tendsto (fun t:ℝ=>(v,t)) (𝓝[>] 0) (𝓝 (v,0)):=tendsto_const_nhds.prodMk_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hj:∀ᶠ t in 𝓝[>] (0:ℝ),g t∈room f u ∧ (g t).2.1<v.2.1:=by
    filter_upwards [eventually_mem_nhdsWithin,hp,hs.eventually (hk.frame.regular_near hk.strong),
      hq.eventually he,hs.eventually (continuousAt_snd.snd.fst.eventually_const_lt (h.free hi))]
      with t ht hj hs he hg
    have ho:Dry (g t):=he hk.frame.well.opposite ht
    have hw:¬circuit (F (g t)):=fun he=>no_event hj.target_mem (.inr (.inr (.inr he)))
    have hh:(g t).1=v.1:=by simp [g,hf]
    refine ⟨⟨(h.bed.skeleton h.shell').1.trans hh.symm,hg.le,(hs ho hw).place,hj⟩,?_⟩
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hl)
  obtain ⟨t,ht,hh⟩:=hj.exists
  exact hh.not_ge (h.low (subset_closure ht))
end Chambers.Sct.Jump.Wire
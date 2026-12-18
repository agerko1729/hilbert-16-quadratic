import AscendBasinWeave261

/-! A first-order weak mark cannot be the endpoint of the descent. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Peak
open FourCycles One.Stable Motion
open Bautin (model)
variable {p : Params} {E : ℝ} {h : Peak p E}

theorem crash_advance {u : ℝ} (he : E≤cutoff p) (cr : Crash h.chart u) (hu : Support h.chart) (ht : h.chart.field.trace h.src=0) (s : h.Radii) (hc : Cross h.chart h.src s.c)
    (hn : 0<Hopf.first (model h.chart) h.src) : False := by
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  have hr : Cross h.chart h.src s.r := s.high.resolve_left (fun hv => (hc.ray.pos.trans_le s.cr).ne' hv.1)
  obtain ⟨L,hL,hl⟩ := positive_test h.origin_zero (h.origin_trace ht) h.origin_det hn hc.ray.pos
  obtain ⟨R,hR,hv,hret⟩ := Last.right_window hr ⟨hL.1,hL.2.le.trans s.cr⟩ hl.ne'
  have hleft : ∀ᶠ u in 𝓝 h.u, 0<Confinement.delta (fit p u).field (a u) L := by
    have hd : ContinuousAt (fun u => Confinement.delta (fit p u).field (a u) L) h.u :=
      (physical ha hs (hret L ⟨le_rfl,(hL.2.trans (s.cr.trans_lt hR)).le⟩)).1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    exact hd.eventually_mem (Ioi_mem_nhds (by rw [ha];exact hl))
  have hright := s.exterior ha hs ha'' (hL.2.trans_le s.cr) hR hv hret
  have hy : 0<(a h.u).2 := by rw [ha];exact h.upper
  obtain ⟨b,hb⟩ := h.same_side cr.positive
  have hA : 0<h.u.1 := h.range.pos
  have hat : ∀ᶠ w in 𝓝 (s.c,h.u), margin p w<0 → h.D a w<0 → side (fit p w.2) b →
      Win (fit p w.2) := by
    filter_upwards [continuousAt_snd.eventually (h.stable hu),
      continuousAt_snd.eventually (continuousAt_fst.eventually_mem (Ioi_mem_nhds hA)),
      continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)),
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hL.2 (s.cr.trans_lt hR)),
      continuousAt_snd.eventually (returns ha hs hret),continuousAt_snd.eventually ha',
      continuousAt_snd.eventually hleft,continuousAt_snd.eventually hright] with w hw hA hy hr hv hz hl hh hm hd hside
    have hi := h.range.toIndex.fit w.2
    obtain ⟨_,hwin⟩ := negative_pulse hi hA hz hy hm hr hv hl hd hh
    exact hw _ _ _ _ _ _ hwin hside
  have hd := (physical ha hs hc.ray).1
  have hslope : col (h.D a) rad (s.c,h.u)≤0 := by
    rw [←radial hd.differentiableAt,d_eq,ha]
    exact (s.mid_slopes ha hs ha'' hc).2
  obtain ⟨v,hv,hsign,h₁,h₂⟩ := slope_down (h.range.at_vertex h.zero h.upper ht).2 cr hs
    (show Cross h.chart (a h.u) s.c by rwa [ha]) hslope b
  change col (margin p) v (s.c,h.u)<0 at h₁
  change col (h.D a) v (s.c,h.u)<0 at h₂
  let P := fun w : Point => margin p w<0 ∧ h.D a w=0 ∧ Win (fit p w.2) ∧ side (fit p w.2) b
  have hinit : ∀ᶠ n in (tail:Filter ℕ), P ((h.nests n).c,h.v n) := by
    filter_upwards [ha'',hb] with n ha hb
    have hh := (h.members n).2.2
    have h₀ := below hh.2.1 (h.nests n) (h.sink n)
    change margin p _<0 ∧ Confinement.delta (fit p (h.v n)).field (a (h.v n)) _=0 ∧ Win (fit p (h.v n)) ∧ _
    rw [ha]
    exact ⟨h₀,sub_eq_zero.mpr (h.nests n).mid.fix,⟨hh.1.target_mem,hh.2⟩,hb⟩
  have hG := (glide_reg v).continuous
  have hpos : E<(glide v ((s.c,h.u),0)).2.2.1 := by rw [stationary];exact h.crash_far cr he
  have hg := hG.continuousAt.snd.snd.fst.eventually_mem (Ioi_mem_nhds hpos)
  apply h.motion (g:=glide v) s.cc hv hinit (Eventually.of_forall (by simp))
  rw [←stationary v (s.c,h.u)] at hat
  filter_upwards [hg,go_down (margin_reg p).contDiffAt.analyticAt h₁,go_down hd h₂,
      hG.continuousAt.eventually hat,keep_glide (x:=s.c) h.range cr hsign] with z hg h₁ h₂ hh hkeep
  refine ⟨hG.continuousAt,fun hi _ ht => ⟨rfl,hg.le,?_⟩⟩
  rcases ht.eq_or_lt with ht|ht
  · have hz : glide v z=z.1 := by simp [glide,←ht]
    rw [hz]
    exact hi.2.2.1
  exact hh ((h₁ ht).trans hi.1) (hi.2.1 ▸ h₂ ht) (hkeep ht.le hi.2.2.2)

theorem restricted_zero (h : Peak p E) (he : E≤floor p) (hc : E≤cutoff p)
    (hn : ¬circuit (model h.chart)) (hu : Support h.chart) :
    Hopf.first (model h.chart) h.src=0 := by
  by_cases hcl : SimpleZeros (model h.chart)
  · exact h.first_zero he ⟨hcl,hn⟩
  obtain ⟨u,g⟩ := h.range.crash h.zero h.upper h.positive hcl
  by_contra hf
  obtain ⟨s⟩ := h.up_limits hn
  have ht := h.crash_weak g hc s hu
  have hm := s.survives ht hf
  obtain ⟨hv,hg⟩ := h.range.at_vertex h.zero h.upper ht
  have hp : 0≤Hopf.first (model h.chart) h.src := by rw [hv];exact hg.nonneg
  exact crash_advance hc g hu ht s hm (lt_of_le_of_ne hp (Ne.symm hf))

end Chambers.Ascend.Basin.Peak
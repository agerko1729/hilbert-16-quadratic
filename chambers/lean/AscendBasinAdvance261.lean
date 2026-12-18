import AscendBasinSlide261
import AscendBasinPush261

/-! A first-order weak mark cannot be the endpoint of the descent. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Peak
open FourCycles One.Stable Motion
open Bautin (model)
variable {p : Params} {E : ℝ} {h : Peak p E}

theorem positive_advance (he : E≤floor p) (hcl : Clear h.chart) (ht : h.chart.field.trace h.src=0) (s : h.Radii) (hc : Cross h.chart h.src s.c)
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
  have hA : 0<h.u.1 := h.range.pos
  have hat : ∀ᶠ w in 𝓝 (s.c,h.u), margin p w<0 → h.D a w<0 →
      Win (fit p w.2) := by
    filter_upwards [continuousAt_snd.eventually (h.zone hcl),
      continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)),
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hL.2 (s.cr.trans_lt hR)),
      continuousAt_snd.eventually (returns ha hs hret),continuousAt_snd.eventually ha',
      continuousAt_snd.eventually hleft,continuousAt_snd.eventually hright] with w hA hy hr hv hz hl hh hm hd
    have hi := h.range.toIndex.fit w.2
    obtain ⟨_,hwin⟩ := negative_pulse hi hA.1 hz hy hm hr hv hl hd hh
    exact hwin.win hi hA.1 hA.2.1 hA.2.2
  have hd := (physical ha hs hc.ray).1
  have hslope : col (h.D a) rad (s.c,h.u)≤0 := by
    rw [←radial hd.differentiableAt,d_eq,ha]
    exact (s.mid_slopes ha hs ha'' hc).2
  obtain ⟨hb,hh⟩ := margin_deriv p (s.c,h.u)
  obtain ⟨v,hv,hu,h₁,h₂⟩ := both_down (Y h.chart) hb hh hslope
    (Basin.push (h.range.at_vertex h.zero h.upper ht).2 hs (show Cross h.chart (a h.u) s.c by rwa [ha]))
  let P := fun w : Point => margin p w<0 ∧ h.D a w=0 ∧ Win (fit p w.2)
  have hinit : ∀ᶠ n in (tail:Filter ℕ), P ((h.nests n).c,h.v n) := by
    filter_upwards [ha''] with n ha
    have hh := (h.members n).2.2
    have h₀ := below hh.2.1 (h.nests n) (h.sink n)
    change margin p _<0 ∧ Confinement.delta (fit p (h.v n)).field (a (h.v n)) _=0 ∧ Win (fit p (h.v n))
    rw [ha]
    exact ⟨h₀,sub_eq_zero.mpr (h.nests n).mid.fix,hh.1.target_mem,hh.2⟩
  have hG := (glide_reg v).continuous
  have hg := h.barrier_gain he hG.continuousAt (stationary v (s.c,h.u)) (by
    intro z
    change _ + z.2*v.2.2.1=_
    rw [hu])
  apply h.motion (g:=glide v) s.cc (show (Y h.chart).2.1<0 from h.range.decrease) hinit (Eventually.of_forall (by simp))
  rw [←stationary v (s.c,h.u)] at hat
  filter_upwards [hg,go_down (margin_reg p).contDiffAt.analyticAt h₁,go_down hd h₂,
      hG.continuousAt.eventually hat] with z hg h₁ h₂ hh
  refine ⟨hG.continuousAt,fun hi hE ht => ⟨?_,hg hE ht,?_⟩⟩
  · change _+z.2*v.2.1=_
    rw [hv]
  rcases ht.eq_or_lt with ht|ht
  · have hz : glide v z=z.1 := by simp [glide,←ht]
    rw [hz]
    exact hi.2.2
  exact hh ((h₁ ht).trans hi.1) (hi.2.1 ▸ h₂ ht)

theorem first_zero (h : Peak p E) (he : E≤floor p) (hcl : Clear h.chart) :
    Hopf.first (model h.chart) h.src=0 := by
  by_contra hn
  obtain ⟨s⟩ := h.limits hcl
  have ht := h.weak he hcl
  have hc := s.survives ht hn
  obtain ⟨hv,hg⟩ := h.range.at_vertex h.zero h.upper ht
  have hf : 0≤Hopf.first (model h.chart) h.src := by rw [hv];exact hg.nonneg
  exact positive_advance he hcl ht s hc (lt_of_le_of_ne hf (Ne.symm hn))
end Chambers.Ascend.Basin.Peak

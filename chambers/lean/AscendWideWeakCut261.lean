import AscendWideVanishing261
import AscendWeakCut261
import AscendHeight261
import AscendWidePush261

/-! A first-order weak mark cannot be the endpoint of the ascent. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles One.Stable Motion
open Confinement (horiz)
open Bautin (model)
variable {p : Params} {E : ℝ} {h : WideLast p E} (hp : LargerSide p) (he : E≤3*p.C)

include hp he in
theorem negative_advance (ho : h.Clear) (s : h.Radii) (hc : Cross h.chart h.src s.c)
    (hn : Hopf.first (model h.chart) h.src<0) : False := by
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  have hr : Cross h.chart h.src s.r := s.high.resolve_left (fun hv => (hc.ray.pos.trans_le s.cr).ne' hv.1)
  obtain ⟨L,hL,hl⟩ := negative_test h.origin_zero (h.origin_trace hp he ho) h.origin_det hn hc.ray.pos
  obtain ⟨R,hR,hv,hret⟩ := Last.right_window hr ⟨hL.1,hL.2.le.trans s.cr⟩ hl.ne
  have hleft : ∀ᶠ u in 𝓝 h.u, Confinement.delta (fit p u).field (a u) L<0 := by
    have hd : ContinuousAt (fun u => Confinement.delta (fit p u).field (a u) L) h.u :=
      (physical ha hs (hret L ⟨le_rfl,(hL.2.trans (s.cr.trans_lt hR)).le⟩)).1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    exact hd.eventually_mem (Iio_mem_nhds (by rw [ha];exact hl))
  have hright := s.exterior hp ha hs ha'' (hL.2.trans_le s.cr) hR hv hret
  have hy : 0<(a h.u).2 := by rw [ha];exact h.upper
  have hA : 0<h.u.1 := h.range.pos
  have hat : ∀ᶠ w in 𝓝 (s.c,h.u), 0<margin p w → 0<h.D a w →
      Nonempty (Stack (fit p w.2) (a w.2)) := by
    filter_upwards [continuousAt_snd.fst.eventually_mem (Ioi_mem_nhds hA),
      continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)),
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hL.2 (s.cr.trans_lt hR)),
      continuousAt_snd.eventually (returns ha hs hret),continuousAt_snd.eventually ha',
      continuousAt_snd.eventually hleft,continuousAt_snd.eventually hright] with w hA hy hr hv hz hl hh hm hd
    exact wide_pulse (larger_fit hp hA) hz hy hm hr hv hl hd hh
  have hd := (physical ha hs hc.ray).1
  have hslope : 0≤col (h.D a) rad (s.c,h.u) := by
    rw [←radial hd.differentiableAt,d_eq,ha]
    exact (s.mid_slopes hp ha hs ha'' hc).2
  obtain ⟨hb,hh⟩ := margin_deriv p (s.c,h.u)
  obtain ⟨v,hv,hu,h₁,h₂⟩ := both_up (Y h.chart) hb hh hslope (push ha hs hc)
  let P := fun w : Point => 0<margin p w ∧ h.D a w=0 ∧ Nonempty (Stack (fit p w.2) (a w.2))
  have hinit : ∀ᶠ n in (tail:Filter ℕ), P ((h.nests n).c,h.v n) := by
    filter_upwards [ha''] with n ha
    have hh := h.mirror n hp
    have h₀ := (wide_alpha hh).mp ((h.nests n).larger_source hh).2
    change 0<margin p _ ∧ Confinement.delta (fit p (h.v n)).field (a (h.v n)) _=0 ∧
      Nonempty (Stack (fit p (h.v n)) (a (h.v n)))
    rw [ha]
    exact ⟨h₀,sub_eq_zero.mpr (h.nests n).mid.fix,⟨h.nests n⟩⟩
  have hG := (glide_reg v).continuous
  have hg := h.barrier_gain he hG.continuousAt (stationary v (s.c,h.u)) (by
    intro z
    change _ + z.2*v.2.2.1=_
    rw [hu])
  apply h.motion hp ho (g:=glide v) s.cc (Y_wide_first h.box) hinit (Eventually.of_forall (by simp))
  rw [←stationary v (s.c,h.u)] at hat
  filter_upwards [hg,go_up (margin_reg p).contDiffAt.analyticAt h₁,go_up hd h₂,
      hG.continuousAt.eventually hat] with z hg h₁ h₂ hh
  refine ⟨hG.continuousAt,fun hi hE ht => ⟨?_,hg hE ht,a (glide v z).2,?_⟩⟩
  · change _+z.2*v.2.1=_
    rw [hv];rfl
  rcases ht.eq_or_lt with ht|ht
  · have hz : glide v z=z.1 := by simp [glide,←ht]
    rw [hz]
    exact hi.2.2
  exact hh (hi.1.trans (h₁ ht)) (hi.2.1 ▸ h₂ ht)

include hp he in
theorem first_zero (h : WideLast p E) (ho : h.Clear) : Hopf.first (model h.chart) h.src=0 := by
  by_contra hn
  obtain ⟨s⟩ := h.limits ho
  have hc := s.survives hp he ho hn
  rcases lt_or_gt_of_ne hn with hf|hf
  · exact negative_advance hp he ho s hc hf
  obtain ⟨a,ha,hs,_,he'⟩ := h.graph
  have hh := (s.mid_slopes hp ha hs he' hc).2
  rw [h.at_vertex hp he ho] at hf
  exact ((h.focused hp he ho).falls hf.le hc).not_ge hh

end Chambers.Ascend.WideLast

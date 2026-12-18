import AscendVanishing261
import AscendHeight261
import AscendPush261

/-! A first-order weak mark cannot be the endpoint of the ascent. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Last
open FourCycles One.Stable Motion
open Confinement (horiz)
open Bautin (model)
variable {p : Params} {E : ℝ} {h : Last p E} (hp : OneSide p) (he : E≤3*p.C)

theorem right_window {m : Plane} {r L : ℝ} (hm : Cross p m r) (hv : L∈Ioc 0 r)
    (hl : Confinement.delta p.field m L≠0) :
    ∃ R, r<R ∧ Confinement.delta p.field m R≠0 ∧
      ∀ y∈Icc L R, Confinement.HasRay p.field m y := by
  have hret := Confinement.disk_return hm.periodic hm.surrounds hm.zero (horiz p) hm.ray.pos hm.launch_mem
  have han : AnalyticOnNhd ℝ (Confinement.delta p.field m) (Ioc 0 r) :=
    fun y hy => ((hret y hy).regular hm.zero).1.sub analyticAt_id
  have hk : ∀ᶠ y in 𝓝[≠] r, Confinement.delta p.field m y≠0 := by
    by_contra h
    exact hl (han.eqOn_of_preconnected_of_frequently_eq
      (g:=fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_Ioc ⟨hm.ray.pos,le_rfl⟩ h hv)
  have ht : ∀ᶠ y in 𝓝 r, Confinement.HasRay p.field m y :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hm.ray.family hm.zero).2
  obtain ⟨u,v,hv',ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨R,hR,he⟩ := ((show ∀ᶠ y in 𝓝[>] r, y∈Ioo r v from Ioo_mem_nhdsGT hv'.2).and
    (hk.filter_mono (nhdsGT_le_nhdsNE _))).exists
  refine ⟨R,hR.1,he,fun y hy => ?_⟩
  rcases le_or_gt y r with hh|hh
  · exact hret y ⟨hv.1.trans_le hy.1,hh⟩
  exact ht ⟨hv'.1.trans hh,hy.2.trans_lt hR.2⟩

include hp he in
theorem negative_advance (s : h.Radii) (hc : Cross h.chart h.src s.c)
    (hn : Hopf.first (model h.chart) h.src<0) : False := by
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  have hr : Cross h.chart h.src s.r := s.high.resolve_left (fun hv => (hc.ray.pos.trans_le s.cr).ne' hv.1)
  obtain ⟨L,hL,hl⟩ := negative_test h.origin_zero (h.origin_trace hp he) h.origin_det hn hc.ray.pos
  obtain ⟨R,hR,hv,hret⟩ := right_window hr ⟨hL.1,hL.2.le.trans s.cr⟩ hl.ne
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
    exact positive_pulse (one_fit hp hA) hz hy hm hr hv hl hd hh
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
    have h₀ := (alpha_neg hh).mp ((h.nests n).profile hh).2.2.1
    change 0<margin p _ ∧ Confinement.delta (fit p (h.v n)).field (a (h.v n)) _=0 ∧
      Nonempty (Stack (fit p (h.v n)) (a (h.v n)))
    rw [ha]
    exact ⟨h₀,sub_eq_zero.mpr (h.nests n).mid.fix,⟨h.nests n⟩⟩
  have hG := (glide_reg v).continuous
  have hg := h.barrier_gain he hG.continuousAt (stationary v (s.c,h.u)) (by
    intro z
    change _ + z.2*v.2.2.1=_
    rw [hu])
  apply h.motion hp (g:=glide v) s.cc (Y_first h.box) hinit (Eventually.of_forall (by simp))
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
theorem first_zero (h : Last p E) : Hopf.first (model h.chart) h.src=0 := by
  by_contra hn
  obtain ⟨s⟩ := h.limits
  have hc := s.survives hp he hn
  rcases lt_or_gt_of_ne hn with hf|hf
  · exact negative_advance hp he s hc hf
  obtain ⟨a,ha,hs,_,he'⟩ := h.graph
  have hh := (s.mid_slopes hp ha hs he' hc).2
  rw [h.at_vertex hp he] at hf
  exact ((h.focused hp he).falls hf.le hc).not_ge hh

end Chambers.Ascend.Last

import AscendWideWindow261
import AscendWideCut261

/-! At a strong extremum keep the middle return fixed, letting its
radius vary. This treats folds and cubic collisions by one argument. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles One.Stable Motion
variable {p : Params} {E : ℝ} (h : WideLast p E) (hp : LargerSide p) (he : E≤3*p.C)

theorem alpha (ht : 0<h.chart.field.trace h.src) {r : ℝ} (hc : Cross h.chart h.src r) :
    h.chart.α<0 := by
  have hm : h.src∈h.chart.field.marks :=
    ⟨_,strong_orbit hc.periodic hc.zero (Confinement.horiz h.chart) ht.ne' hc.surrounds⟩
  rcases Params.sign_of_upper_mark h.range.hp h.upper hm with hh|hh|hh
  · exact (ht.not_gt hh.1).elim
  · exact (ht.ne' hh.1).elim
  exact hh.2

include h he in
theorem barrier_gain {x : ℝ} {g : Point × ℝ → Point}
    (hc : ContinuousAt g ((x,h.u),0)) (ho : g ((x,h.u),0)=(x,h.u))
    (hv : ∀ z, (g z).2.2.1=z.1.2.2.1+z.2*(Y h.chart).2.2.1) :
    ∀ᶠ z in 𝓝 ((x,h.u),(0:ℝ)), E≤z.1.2.2.1 → 0≤z.2 → E≤(g z).2.2.1 := by
  rcases h.barrier.eq_or_lt with e|e
  · have ht : h.chart.e≤3*h.chart.C := by change h.u.2.1≤3*p.C;rwa [←e]
    apply Eventually.of_forall
    intro z hz h'
    rw [hv]
    exact hz.trans (le_add_of_nonneg_right (mul_nonneg h' (Y_wide_second h.box h.range ht).le))
  have hh : E<(g ((x,h.u),0)).2.2.1 := by rw [ho];exact e
  exact (hc.snd.snd.fst.eventually_mem (Ioi_mem_nhds hh)).mono (fun _ hz _ _ => hz.le)

include h hp he in
theorem weak (ho : h.Clear) : h.chart.field.trace h.src=0 := by
  by_contra hx
  have ht := lt_of_le_of_ne h.tr_nonneg (Ne.symm hx)
  obtain ⟨s⟩ := h.limits ho
  have hc : Cross h.chart h.src s.c := s.mid.resolve_left (fun hh => hx hh.2)
  have hr : Cross h.chart h.src s.r := s.high.resolve_left (fun hh => hx hh.2)
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  obtain ⟨L,R,hL,hl,hR,_,hn,hh⟩ := window hr ht hc.ray.pos s.cr
  have ht' : ∀ r∈Icc L R, Confinement.HasRay h.chart.field h.src r :=
    fun _ h => hh _ ⟨hL.trans_le h.1,h.2⟩
  have hn' := s.exterior hp ha hs ha'' (hl.trans_le s.cr) hR hn ht'
  obtain ⟨hm,hmd⟩ := s.mid_slopes hp ha hs ha'' hc
  let P := fun z : Point => h.D a z=0 ∧ 0<col (h.D a) rad z
  have hinit : ∀ᶠ n in (tail:Filter ℕ), P ((h.nests n).c,h.v n) := by
    filter_upwards [hm,ha''] with n hm he
    refine ⟨?_,hm⟩
    change Confinement.delta (fit p (h.v n)).field (a (h.v n)) (h.nests n).c=0
    rw [he]
    exact sub_eq_zero.mpr (h.nests n).mid.fix
  have htr : ∀ᶠ v in 𝓝 h.u, 0<(fit p v).field.trace (a v) := by
    have hu : ContinuousAt (fun v => (fit p v).field.trace (a v)) h.u := by
      have hv := hs.continuousAt
      simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy]
      fun_prop
    exact hu.eventually_mem (Ioi_mem_nhds (by rw [ha];exact ht))
  have pos : 0<(a h.u).2 := by rw [ha];exact h.upper
  have hg' : ∀ᶠ w in 𝓝 (s.c,h.u), P w → Nonempty (Stack (fit p w.2) (a w.2)) := by
    filter_upwards [continuousAt_snd.eventually htr,continuousAt_snd.eventually ha',
      continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds pos)),
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hl (s.cr.trans_lt hR)),
      continuousAt_snd.eventually (returns ha hs ht'),continuousAt_snd.eventually hn',
      (physical ha hs hc.ray).1.eventually_analyticAt] with z ht he hy hx hh hn ha hP
    apply gain ht he hy hx.2 (fun t h => hh t ⟨hx.1.le.trans h.1,h.2⟩) hn hP.1
    rw [←d_eq h a,radial ha.differentiableAt]
    exact hP.2
  obtain ⟨g⟩ : Nonempty (Guide (h.D a) (s.c,h.u) (Y h.chart)) :=
    guided h.range.hp h.range.left h.range.right (h.alpha ht hc) (.inr ⟨h.range.theta,h.box.beta.le⟩)
      ha hs hc hmd
  have hv := h.barrier_gain he g.smooth.continuousAt g.origin g.second
  apply h.motion hp ho (g:=g.path) s.cc (Y_wide_first h.box) hinit
    (g.begins.mono (fun _ h => congrArg Prod.snd h))
  rw [←g.origin] at hg'
  filter_upwards [g.smooth.eventually_analyticAt,g.level,g.keeps,hv,g.smooth.continuousAt.eventually hg']
    with z hh hl hk hb hg
  refine ⟨hh.continuousAt,fun hP hE ht => ⟨g.first z,hb hE ht,_,hg ?_⟩⟩
  exact ⟨hl.trans hP.1,hk ht hP.2⟩

end Chambers.Ascend.WideLast

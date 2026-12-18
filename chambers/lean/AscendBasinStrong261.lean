import AscendBasinWindow261
import AscendBasinObstruct261
import AscendBasinDecline261
/-! A strong mark is incompatible with a clear minimum. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Peak
open FourCycles One.Stable Motion
variable {p : Params} {E : ℝ}

theorem zone (h : Peak p E) (hu : Clear h.chart) :
    ∀ᶠ v in 𝓝 h.u, 0<(fit p v).A ∧ 0≤(fit p v).β ∧ Clear (fit p v) := by
  have hh : 0<h.u.1 := h.range.pos
  have hv : 0<(fit p h.u).β := h.range.theta.trans h.range.back
  filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds hh),
    (beta_cont p h.u hh).eventually_mem (Ioi_mem_nhds hv),hu.zone h.range.infinity] with z ha hb hc
  exact ⟨ha,hb.le,hc⟩

theorem weak (h : Peak p E) (he : E≤floor p) (hu : Clear h.chart) : h.chart.field.trace h.src=0 := by
  by_contra hx
  have ht := lt_of_le_of_ne h.tr_le hx
  obtain ⟨s⟩ := h.limits hu
  have hc : Cross h.chart h.src s.c := s.mid.resolve_left (fun hh => hx hh.2)
  have hr : Cross h.chart h.src s.r := s.high.resolve_left (fun hh => hx hh.2)
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  obtain ⟨L,R,hL,hl,hR,_,hn,hh⟩ := sink_window hr ht hc.ray.pos s.cr
  have ht' : ∀ r∈Icc L R, Confinement.HasRay h.chart.field h.src r :=
    fun _ h => hh _ ⟨hL.trans_le h.1,h.2⟩
  have hn' := s.exterior ha hs ha'' (hl.trans_le s.cr) hR hn ht'
  obtain ⟨hm,hmd⟩ := s.mid_slopes ha hs ha'' hc
  let P := fun z : Point => h.D a z=0 ∧ col (h.D a) rad z<0
  have hinit : ∀ᶠ n in (tail:Filter ℕ), P ((h.nests n).c,h.v n) := by
    filter_upwards [hm,ha''] with n hm he
    refine ⟨?_,hm⟩
    change Confinement.delta (fit p (h.v n)).field (a (h.v n)) (h.nests n).c=0
    rw [he]
    exact sub_eq_zero.mpr (h.nests n).mid.fix
  have htr : ∀ᶠ v in 𝓝 h.u, (fit p v).field.trace (a v)<0 := by
    have hu : ContinuousAt (fun v => (fit p v).field.trace (a v)) h.u := by
      have hv := hs.continuousAt
      simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy]
      fun_prop
    exact hu.eventually_mem (Iio_mem_nhds (by rw [ha];exact ht))
  have pos : 0<(a h.u).2 := by rw [ha];exact h.upper
  have hg' : ∀ᶠ w in 𝓝 (s.c,h.u), P w → Win (fit p w.2) := by
    filter_upwards [continuousAt_snd.eventually (h.zone hu),continuousAt_snd.eventually htr,continuousAt_snd.eventually ha',
      continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds pos)),
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hl (s.cr.trans_lt hR)),
      continuousAt_snd.eventually (returns ha hs ht'),continuousAt_snd.eventually hn',
      (physical ha hs hc.ray).1.eventually_analyticAt] with z hv ht he hy hx hh hn ha hP
    have hd : deriv (Confinement.delta (fit p z.2).field (a z.2)) z.1<0 := by
      rw [←d_eq h a,radial ha.differentiableAt]
      exact hP.2
    obtain ⟨_,_,_,hw⟩ := gain ht he hy hx.2 (fun t h => hh t ⟨hx.1.le.trans h.1,h.2⟩) hn hP.1 hd
    exact hw.win (h.range.toIndex.fit z.2) hv.1 hv.2.1 hv.2.2
  obtain ⟨g⟩ : Nonempty (Decline (h.D a) (s.c,h.u) (Y h.chart)) :=
    guided h.range ha hs hc ht hmd
  have hv := h.barrier_gain he g.smooth.continuousAt g.origin g.second
  apply h.motion (g:=g.path) s.cc (show (Y h.chart).2.1<0 from h.range.decrease) hinit
    (g.begins.mono (fun _ h => congrArg Prod.snd h))
  rw [←g.origin] at hg'
  filter_upwards [g.smooth.eventually_analyticAt,g.level,g.keeps,hv,g.smooth.continuousAt.eventually hg']
    with z hh hl hk hb hg
  refine ⟨hh.continuousAt,fun hP hE ht => ⟨g.first z,hb hE ht,hg ?_⟩⟩
  exact ⟨hl.trans hP.1,hk ht hP.2⟩

end Chambers.Ascend.Basin.Peak

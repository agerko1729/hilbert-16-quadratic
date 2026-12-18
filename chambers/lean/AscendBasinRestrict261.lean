import AscendBasinNorth261

/-! A passive collision does not prevent the strong
mark from descending while the return band is intact. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles One.Stable Motion
variable {p : Params} {E : ℝ}

def Support (p : Params) := ∀ᶠ u in 𝓝 (base p),
  ∀ m L I J R, Waves (fit p u) m L I J R → Area (fit p u) → SimpleZeros (Bautin.model (fit p u)) → Win (fit p u)

theorem support_indefinite (hc : 0≤p.C) : Support p :=
  Eventually.of_forall fun _ _ _ _ _ _ w h hs => w.firm h.toIndex h.pos (h.theta.trans h.back).le hc hs

namespace Peak

theorem stable (h : Peak p E) (hu : Support h.chart) :
    ∀ᶠ v in 𝓝 h.u, ∀ m L I J R b, Waves (fit p v) m L I J R → side (fit p v) b → Win (fit p v) := by
  have hh : 0<h.u.1 := h.range.pos
  have hv : 0<(fit p h.u).β := h.range.theta.trans h.range.back
  filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds hh),
    (beta_cont p h.u hh).eventually_mem (Ioi_mem_nhds hv),hu] with z ha hb hc m L I J R b hw hs
  obtain ⟨s,_⟩ := hw.roots
  have hj := area ((h.range.toIndex.fit z).sink ha hb.le s hw.sink) s
  exact hc m L I J R hw hj (hj.open_side hw.zero hw.pos (good_det s.good) hs)

theorem crash_weak (h : Peak p E) {v : ℝ} (cr : Crash h.chart v) (he : E≤cutoff p)
    (s : h.Radii) (hu : Support h.chart) : h.chart.field.trace h.src=0 := by
  by_contra hx
  have ht := lt_of_le_of_ne h.tr_le hx
  obtain ⟨b,hb⟩ := h.same_side cr.positive
  have hc : Cross h.chart h.src s.c := s.mid.resolve_left (fun hh => hx hh.2)
  have hr : Cross h.chart h.src s.r := s.high.resolve_left (fun hh => hx hh.2)
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  obtain ⟨L,R,hL,hl,hR,_,hn,hh⟩ := sink_window hr ht hc.ray.pos s.cr
  have ht' : ∀ r∈Icc L R, Confinement.HasRay h.chart.field h.src r :=
    fun _ h => hh _ ⟨hL.trans_le h.1,h.2⟩
  have hn' := s.exterior ha hs ha'' (hl.trans_le s.cr) hR hn ht'
  obtain ⟨hm,hmd⟩ := s.mid_slopes ha hs ha'' hc
  let P := fun z : Point => h.D a z=0 ∧ col (h.D a) rad z<0 ∧ side (fit p z.2) b
  have hinit : ∀ᶠ n in (tail:Filter ℕ), P ((h.nests n).c,h.v n) := by
    filter_upwards [hm,ha'',hb] with n hm he hb
    refine ⟨?_,hm,hb⟩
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
    filter_upwards [continuousAt_snd.eventually (h.stable hu),continuousAt_snd.eventually htr,continuousAt_snd.eventually ha',
      continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds pos)),
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hl (s.cr.trans_lt hR)),
      continuousAt_snd.eventually (returns ha hs ht'),continuousAt_snd.eventually hn',
      (physical ha hs hc.ray).1.eventually_analyticAt] with z hv ht he hy hx hh hn ha hP
    have hd : deriv (Confinement.delta (fit p z.2).field (a z.2)) z.1<0 := by
      rw [←d_eq h a,radial ha.differentiableAt]
      exact hP.2.1
    obtain ⟨_,_,_,hw⟩ := gain ht he hy hx.2 (fun t h => hh t ⟨hx.1.le.trans h.1,h.2⟩) hn hP.1 hd
    exact hv _ _ _ _ _ _ hw hP.2.2
  have hh' : ∃ (y : Point) (g : Decline (h.D a) (s.c,h.u) y) (d : Base),
      y.2.1<0 ∧ HasDerivAt (fun t => (g.path ((s.c,h.u),t)).2) d 0 ∧ signed b (speed h.chart v d) := by
    have he : a (base h.chart)=h.src := ha
    exact avoid h.range cr hs (he.symm ▸ hc) (he.symm ▸ ht) (he.symm ▸ hmd) b
  obtain ⟨y,g,d,hy,hgd,hd⟩ := hh'
  have hpos : E<(g.path ((s.c,h.u),0)).2.2.1 := by rw [g.origin];exact h.crash_far cr he
  have hv := g.smooth.continuousAt.snd.snd.fst.eventually_mem (Ioi_mem_nhds hpos)
  have hg₀ := h.range.keep_side cr (analyticAt_snd.comp g.smooth) (congrArg Prod.snd g.origin) hgd hd
  apply h.motion (g:=g.path) s.cc hy hinit
    (g.begins.mono (fun _ h => congrArg Prod.snd h))
  rw [←g.origin] at hg'
  filter_upwards [g.smooth.eventually_analyticAt,g.level,g.keeps,hv,g.smooth.continuousAt.eventually hg',
    hg₀,continuousAt_fst.eventually g.begins] with z hh hl hk hb hg hkeep hbegin
  refine ⟨hh.continuousAt,fun hP _ ht => ⟨g.first z,hb.le,hg ?_⟩⟩
  refine ⟨hl.trans hP.1,hk ht hP.2.1,hkeep ht ?_⟩
  change side (fit p (g.path (z.1,0)).2) b
  rw [hbegin];exact hP.2.2

theorem restricted_weak (h : Peak p E) (he : E≤floor p) (hc : E≤cutoff p)
    (hn : ¬circuit (Bautin.model h.chart)) (hs : Support h.chart) : h.chart.field.trace h.src=0 := by
  by_cases hu : SimpleZeros (Bautin.model h.chart)
  · exact h.weak he ⟨hu,hn⟩
  obtain ⟨v,cr⟩ := h.range.crash h.zero h.upper h.positive hu
  exact h.crash_weak cr hc (h.up_limits hn).some hs

end Peak
end Chambers.Ascend.Basin

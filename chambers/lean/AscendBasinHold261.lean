import AscendBasinLower261

/-! A strong minimum in a fixed angular slice
has only nonpositive exterior tests. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Peak
open FourCycles One.Stable Motion
open Bautin (model)
variable {p : Params} {E L R : ℝ} {a : Base → Plane}
structure Hold (h : Peak p E) where
  c : ℝ
  valid : Cross h.chart h.src c
  cc : Tendsto (fun n => (h.nests n).c) tail (𝓝 c)

theorem Hold.slopes {h : Peak p E} (s : Hold h) (ha : a h.u=h.src) (hs : AnalyticAt ℝ a h.u)
    (he : ∀ᶠ n in (tail:Filter ℕ), a (h.v n)=h.a n) :
    (∀ᶠ n in (tail:Filter ℕ), col (h.D a) rad ((h.nests n).c,h.v n)<0) ∧
      deriv (Confinement.delta h.chart.field h.src) s.c≤0 := by
  have hd := (physical ha hs s.valid.ray).1
  have ht := s.cc.prodMk_nhds h.near
  have hg : ∀ᶠ n in (tail:Filter ℕ), col (h.D a) rad ((h.nests n).c,h.v n)<0 := by
    filter_upwards [he,ht.eventually hd.eventually_analyticAt] with n he ha
    rw [←radial ha.differentiableAt,d_eq,he]
    exact (Basin.slopes (h.nests n) (h.members n).2.2.1.target_mem (h.sink n)).2.1
  refine ⟨hg,?_⟩
  have hh := le_of_tendsto ((col_reg hd rad).continuousAt.tendsto.comp ht) (hg.mono (fun _ h => h.le))
  rw [←radial hd.differentiableAt,d_eq,ha] at hh
  exact hh

theorem steady (h : Peak p E) (hu : Support h.chart) (hs : SimpleZeros (model h.chart)) :
    ∀ᶠ v in 𝓝 h.u, ∀ m L I J R, Waves (fit p v) m L I J R → Win (fit p v) := by
  have hh : 0<h.u.1 := h.range.pos
  have hv : 0<(fit p h.u).β := h.range.theta.trans h.range.back
  filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds hh),
    (beta_cont p h.u hh).eventually_mem (Ioi_mem_nhds hv),hu,
    (fit_cont p).continuousAt.eventually (Zeros.simple_persists (leading_of_good_infinity h.range.infinity) hs)]
    with z ha hb hc hs m L I J R hw
  obtain ⟨s,_⟩ := hw.roots
  have hj := area ((h.range.toIndex.fit z).sink ha hb.le s hw.sink) s
  exact hc m L I J R hw hj hs
theorem no_exterior_simple (h : Peak p E) (hss : SimpleZeros (model h.chart)) (he : E≤floor p)
    (s : Hold h) (hu : Support h.chart) (ht : h.chart.field.trace h.src<0)
    (hl : L<s.c) (hR : s.c<R) (ht' : ∀ r∈Icc L R,Confinement.HasRay h.chart.field h.src r)
    (hD : 0<δ h.chart h.src R) : False := by
  have hc := s.valid
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  have hn' : ∀ᶠ u in 𝓝 h.u, 0<Confinement.delta (fit p u).field (a u) R := by
    have hh : ContinuousAt (fun u => Confinement.delta (fit p u).field (a u) R) h.u :=
      (physical ha hs (ht' R ⟨(hl.trans hR).le,le_rfl⟩)).1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    exact hh.eventually_mem (Ioi_mem_nhds (by rw [ha];exact hD))
  obtain ⟨hm,hmd⟩ := s.slopes ha hs ha''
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
    filter_upwards [continuousAt_snd.eventually (h.steady hu hss),continuousAt_snd.eventually htr,continuousAt_snd.eventually ha',
      continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds pos)),
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hl (hR)),
      continuousAt_snd.eventually (returns ha hs ht'),continuousAt_snd.eventually hn',
      (physical ha hs hc.ray).1.eventually_analyticAt] with z hv ht he hy hx hh hn ha hP
    have hd : deriv (Confinement.delta (fit p z.2).field (a z.2)) z.1<0 := by
      rw [←d_eq h a,radial ha.differentiableAt]
      exact hP.2
    obtain ⟨_,_,_,hw⟩ := gain ht he hy hx.2 (fun t h => hh t ⟨hx.1.le.trans h.1,h.2⟩) hn hP.1 hd
    exact hv _ _ _ _ _ hw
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

theorem no_exterior_crash (h : Peak p E) {v : ℝ} (cr : Crash h.chart v) (he : E≤cutoff p)
    (s : Hold h) (hu : Support h.chart) (ht : h.chart.field.trace h.src<0)
    (hl : L<s.c) (hR : s.c<R) (ht' : ∀ r∈Icc L R,Confinement.HasRay h.chart.field h.src r)
    (hD : 0<δ h.chart h.src R) : False := by
  have hc := s.valid
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  have hn' : ∀ᶠ u in 𝓝 h.u, 0<Confinement.delta (fit p u).field (a u) R := by
    have hh : ContinuousAt (fun u => Confinement.delta (fit p u).field (a u) R) h.u :=
      (physical ha hs (ht' R ⟨(hl.trans hR).le,le_rfl⟩)).1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    exact hh.eventually_mem (Ioi_mem_nhds (by rw [ha];exact hD))
  obtain ⟨hm,hmd⟩ := s.slopes ha hs ha''
  obtain ⟨b,hb⟩ := h.same_side cr.positive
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
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hl (hR)),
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

theorem Hold.restricted {h : Peak p E} (s : Hold h) (he : E≤floor p) (hc : E≤cutoff p)
    (hu : Support h.chart) (ht : h.chart.field.trace h.src<0)
    (hl : L<s.c) (hR : s.c<R) (ht' : ∀ r∈Icc L R,Confinement.HasRay h.chart.field h.src r) :
    δ h.chart h.src R≤0 := by
  by_contra! hn
  by_cases hs : SimpleZeros (model h.chart)
  · exact no_exterior_simple h hs he s hu ht hl hR ht' hn
  obtain ⟨v,cr⟩ := h.range.crash h.zero h.upper h.positive hs
  exact no_exterior_crash h cr hc s hu ht hl hR ht' hn

end Chambers.Ascend.Basin.Peak
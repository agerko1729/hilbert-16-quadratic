import AscendFenceShear261

/-! A strong four-cycle maximum with compact upper roots
forces a cubic contact and nonpositive shear response. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles One.Stable Motion
variable {p : Params} {E : ℝ} {h : WideLast p E}

theorem flat (s : h.Radii) (hp : LargerSide p) (hd : h.Dual)
    (ht : 0<h.chart.field.trace h.src) {a : Base → Plane} (ha : a h.u=h.src)
    (hs : AnalyticAt ℝ a h.u) (ha' : ∀ᶠ v in 𝓝 h.u, (fit p v).field.eval (a v)=0)
    (ha'' : ∀ᶠ n in (tail:Filter ℕ), a (h.v n)=h.a n) :
    col (h.D a) rad (s.c,h.u)=0 ∧ Q (h.D a) (s.c,h.u) rad rad=0 ∧
      Q (h.D a) (s.c,h.u) rad shear * col (h.D a) bias (s.c,h.u) -
        col (h.D a) shear (s.c,h.u) * Q (h.D a) (s.c,h.u) rad bias ≤ 0 := by
  have hx := ht.ne'
  have hc : Cross h.chart h.src s.c := s.mid.resolve_left (fun hh => hx hh.2)
  have hr : Cross h.chart h.src s.r := s.high.resolve_left (fun hh => hx hh.2)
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
  have han := (physical ha hs hc.ray).1
  have hslope : 0≤col (h.D a) rad (s.c,h.u) := by
    rw [←radial han.differentiableAt,d_eq,ha]
    exact hmd
  let P' := fun z : Point => h.D a z=0 ∧ 0≤col (h.D a) rad z
  have hbase : P' (s.c,h.u) := by
    refine ⟨?_,hslope⟩
    change Confinement.delta h.chart.field (a h.u) s.c=0
    rw [ha]; exact sub_eq_zero.mpr hc.fix
  by_contra hn
  obtain ⟨g⟩ : Nonempty (Shearing (h.D a) (s.c,h.u)) := by
    apply shearing han hslope
    intro he
    exact ⟨push ha hs hc he,pushE ha hs hc he,fun he' => lt_of_not_ge fun hv => hn ⟨he,he',hv⟩⟩
  let u := fun z => (g.path z).2
  have ht := s.cc.prodMk_nhds h.near
  have h₀ : u ((s.c,h.u),0)=h.u := congrArg Prod.snd g.origin
  have hi : ∀ᶠ n in (tail:Filter ℕ), u (((h.nests n).c,h.v n),0)=h.v n ∧ P' ((h.nests n).c,h.v n) := by
    filter_upwards [ht.eventually g.begins,hinit] with n hh hs
    exact ⟨congrArg Prod.snd hh,hs.1,hs.2.le⟩
  apply h.tilt_step hp hd ht h₀ hi hbase
  have hβ : ∀ᶠ v in 𝓝 h.u, 0<(fit p v).β :=
    (beta_cont p h.u h.range.pos).eventually_mem (Ioi_mem_nhds h.box.beta)
  rw [←g.origin] at hg'
  rw [←h₀] at hβ
  filter_upwards [g.smooth.eventually_analyticAt,g.level,g.opens,g.forces,
    g.smooth.continuousAt.eventually hg',continuousAt_fst.eventually g.begins,
    g.smooth.continuousAt.snd.eventually hβ] with z hh hl hk hb hg hz hβ
  refine ⟨hh.continuousAt.snd,fun hP ht => ⟨?_,hβ.le,_,hg ⟨hl.trans hP.1,hk ht hP.2⟩⟩⟩
  unfold u
  rw [hz]
  exact hb ht

end Chambers.Ascend.WideLast

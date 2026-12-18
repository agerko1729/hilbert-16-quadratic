import AscendShelfApproach261

/-! The limiting nonattracting middle return is either
nonzero or collapses at a higher order mark. Both cases
exclude the low-index boundary. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf.Approach
open FourCycles Confinement One.Stable
open FourCycles.Focus.General (D4 mode F4 order)
open Bautin (model)
open ChamberFlightRadius (euclid)
variable {x : U} {v : Site} (h : Approach x v)

theorem contracts (htr : tr (model h.chart) h.src=0) {R : ℝ} (hr : 0<R) {r : ℕ → ℝ} (ha : Tendsto r atTop (𝓝 0))
    (hc : ∀ n, Cross (form (h.z n)) (h.a n) (r n)) :
    ∀ᶠ n in atTop, Set.range (hc n).L.z ∈ Chambers.Hopf.small (h.arrival n).1 (h.a n) R := by
  have ht := Chambers.Hopf.zeroTrace htr h.origin_det
  obtain ⟨δ,hδ,hh⟩ := shrinks ht hr
  have hs : Continuous (fun w : Plane × ℝ => launch w.1 w.2) := by unfold launch;fun_prop
  have ha' : Tendsto (fun n => launch (h.a n) (r n)) atTop (𝓝 h.src) := by
    have hk := (hs.tendsto (h.src,0)).comp (h.marks.prodMk_nhds ha)
    simpa [Function.comp_def,launch,show ((0,0):Plane)=0 from rfl] using hk
  filter_upwards [((Chambers.Hopf.params.tendsto _).comp h.lands).eventually hh,
    ha'.eventually (Metric.ball_mem_nhds _ hδ)] with n hn hs
  simp only [Function.comp_apply,arrival,model_field,Flow.field_coefficients] at hn
  simp only [Chambers.Hopf.small,arrival,model_field]
  exact ⟨(hc n).periodic,hn (horiz _) (hc n).zero _ (hc n).periodic (hc n).surrounds
    ⟨_,(hc n).launch_mem,hs⟩⟩

theorem flat (hc : Tendsto (fun n => (h.nests n).c) atTop (𝓝 0)) :
    Hopf.first (model h.chart) h.src=0 := by
  by_contra hn
  have hz := Chambers.Hopf.zeroTrace h.origin_trace h.origin_det
  have hD : D4 (mode (field (model h.chart)) h.src)≠0 := right_ne_zero_of_mul hn
  obtain ⟨R,hR,hh⟩ := Chambers.Hopf.upper (order hz (F4 _) hD) hz h.origin_zero
  have hl : Tendsto (fun n => (h.nests n).l) atTop (𝓝 0) :=
    squeeze_zero (fun n => (h.nests n).low.ray.pos.le) (fun n => (h.nests n).lc.le) hc
  obtain ⟨n,h₁,h₂,h₃⟩ := ((h.lands.eventually hh).and ((h.contracts h.origin_trace hR hl
    (fun n => (h.nests n).low)).and (h.contracts h.origin_trace hR hc (fun n => (h.nests n).mid)))).exists
  have he' : vel (h.arrival n).1 (h.arrival n).2=0 := (evalu _ _).symm.trans (h.nests n).low.zero
  have hu := Set.encard_le_one_iff_subsingleton.mp (h₁ he')
  exact Last.separated (h.nests n).low (h.nests n).mid (h.nests n).lc.ne (hu h₂ h₃)

theorem size_index (hz : Hopf.first (model h.chart) h.src=0) : 1/3<h.chart.q := by
  have hq := h.focused.low hz
  unfold Focused.u at hq
  rw [div_lt_iff₀ (add_pos zero_lt_one h.range.pos)] at hq
  have hs : Focused.strength h.chart≤5 := h.frame.size
  unfold Focused.strength at hs
  have ha : 1+h.chart.A<3 := by linarith only [hq,hs]
  have hv := mul_lt_mul_of_pos_left ha h.range.left
  linarith only [hq,hv]

theorem strength : 1/3<h.chart.q ∧ Short h.chart ∧
    (Hopf.first (model h.chart) h.src=0 ∨
      ∃ r,Cross h.chart h.src r ∧ 0≤deriv (Confinement.delta h.chart.field h.src) r) := by
  let q (n : ℕ) := form (h.z n)
  have he (n : ℕ) : LargerSide (q n) := (h.members n).1.1
  have hb (n : ℕ) : 0≤(q n).β := (h.members n).1.2.1.le
  have hc : ChamberPeriodicLimit.converges (fun n => (q n).field) h.chart.field :=
    (smooth (v:=v) h.range.left).continuousAt.tendsto.comp h.fields
  choose G P r hmem hG hs hr ht using fun n =>
    middle_hits (h.nests n).mid ((h.nests n).larger_slopes (he n) (hb n)).2.1.le
  have H : ChamberFlightConvergence.Returns q h.a G true P r :=
    ⟨fun n => (h.nests n).low.zero,hs,hG,hr,Eventually.of_forall ht⟩
  let b (n : ℕ) := launch (h.a n) (h.nests n).c
  rcases ChamberFlightConvergence.sequence H hc h.marks
    ⟨h.range.pos,h.range.left,h.range.right⟩ h.focused.positive (gap_larger h.range)
    (h.frame.clear h.height) with hu|hu
  · have hbt : Tendsto (fun n => (b n).1) atTop (𝓝 h.src.1) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [hu.2 ε he] with n hn
      have hm := hn (b n) (hmem n)
      have hv := ChamberFlightRadius.euclid_sq (b n-h.src)
      rw [Real.dist_eq,abs_lt]
      simp only [Prod.fst_sub] at hv
      have hpos := ChamberFlightRadius.euclid_nonneg (b n-h.src)
      constructor <;> nlinarith only [hv,hm,hpos,he,sq_nonneg (b n-h.src).2]
    have hz := h.flat (by simpa [b,launch,src,chart] using (hbt.sub h.marks.fst_nhds))
    have hq := h.size_index hz
    refine ⟨hq,?_,.inl hz⟩
    obtain ⟨b,hB⟩ := h.frame.box h.height hq
    choose B hw using fun n => (h.nests n).full_box (he n) (hb n)
    let p := h.chart
    let m := h.src
    have ha : p.A≤m.2 := le_rfl
    intro y hy
    rcases lt_or_ge (N p y) 0 with hl|hl
    swap
    · exact hB.short (by linarith [hy.1]) hy.2 hy.1.ne' hl
    have hg : Continuous (fun t : Site => N (form t) y) := by simp only [N,form];fun_prop
    have hneg : ∀ᶠ n in atTop, N (q n) y<0 :=
      (hg.continuousAt.tendsto.comp h.fields).eventually (Iio_mem_nhds hl)
    have hp : 0<m.2-y := sub_pos.mpr (hy.2.trans_le ha)
    obtain ⟨n,hn,hyn,hh⟩ := (hneg.and ((h.fields.snd_nhds.fst_nhds.eventually (Ioi_mem_nhds hy.2)).and
      (hu.2 (m.2-y) hp))).exists
    obtain ⟨z,hz,hzy⟩ := (hw n).reaches (hG n) (hr n) (ht n) ⟨hy.1,hyn⟩ hn
    have hdist : euclid (z-m)<m.2-y := hh z hz
    have hsq := ChamberFlightRadius.euclid_sq (z-m)
    simp only [Prod.snd_sub] at hsq
    have lower : m.2-z.2 ≤ euclid (z-m) := by
      nlinarith only [hsq,sq_nonneg (z-m).1,ChamberFlightRadius.euclid_nonneg (z-m)]
    linarith only [lower,hzy,hdist]
  obtain ⟨_,_,_,_,L,_,J,_⟩ := hu
  obtain ⟨Q,z,hQ⟩ := J.returns
  have hQ' : 1≤deriv Q z := (J.physical hQ).2
  have hq : 1/3<h.chart.q := by
    by_contra! hn
    obtain ⟨_,_,d,he⟩ := Saddle.flights_of_return h.range.hp J.upper hQ
    have hv := h.focused.toRegularEnd.duration (.inl hn) (d.paired h.range.hp)
    rw [he,Real.one_le_exp_iff,sub_nonneg] at hQ'
    exact hv.not_ge hQ'
  obtain ⟨B,hB⟩ := h.frame.box h.height hq
  have hz : h.chart.field.eval h.src=0 := h.focused.zero
  refine ⟨hq,fun _ hy => hB.projection J.upper hQ hQ' hz le_rfl J.enclosed hy,.inr ?_⟩
  obtain ⟨a,_,ha,hmem⟩ := launches hQ.periodic J.enclosed
  have hh := disk_return hQ.periodic J.enclosed hz (horiz _) ha (hmem true) _ ⟨ha,le_rfl⟩
  have hd := periodic_fixed hQ.periodic J.enclosed hz (horiz _) ha (hmem true)
  obtain ⟨G,hg,hP⟩ := hh.orbit hz hd
  have hv : launch h.src (a true)∈G∩markRay h.src := hg.symm ▸ mem_singleton _
  rw [hP.periodic.eq_of_mem hQ.periodic hv.1 (hmem true)] at hP
  refine ⟨_,⟨hz,h.range.pos,hh,hd⟩,?_⟩
  rw [delta_eq hh hz,sub_nonneg]
  exact (J.physical hP).2

end Chambers.Ascend.Shelf.Approach
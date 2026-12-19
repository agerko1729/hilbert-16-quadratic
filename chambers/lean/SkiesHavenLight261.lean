import AscendBasinParcel261
/-! The compactness argument used for three cycles in AscendBasinParcel261
only needs one nonexpanding return. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
open Bautin (model)
open Chambers.Ascend.Basin.Peak (tail tail_le)
structure Light where
  chart : Params
  src : Plane
  range : Area chart
  zero : chart.field.eval src=0
  upper : 0<src.2
  positive:0<chart.field.det src
  v : ℕ → Params
  a : ℕ → Plane
  fields : Tendsto (fun n => code (v n)) atTop (𝓝 (code chart))
  marks : Tendsto a atTop (𝓝 src)
  x:ℕ→ℝ
  hits:∀n,Cross (v n) (a n) (x n)
  down:∀n,deriv (Confinement.delta (v n).field (a n)) (x n) ≤ 0
namespace Light
variable (h:Light)
def LimitRoot (c:ℝ):=c=0∨Cross h.chart h.src c
theorem mid_tight (hq : 0<h.chart.q) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (c : ℝ), h.LimitRoot c ∧
      Tendsto (fun n => (h.x (φ n))) tail (𝓝 c) := by
  let q := h.v
  have hc : ChamberPeriodicLimit.converges (fun n => (q n).field) h.chart.field :=
    by
    have hv : 1+2*h.chart.q≠0 := h.range.bank.ne'
    have he : ContinuousAt (fun z => Flow.coefficients (form z).field) (code h.chart) := by
      apply continuousAt_pi.mpr
      intro i
      fin_cases i <;> simp [Flow.coefficients,form,Params.field] <;>
        fun_prop (disch := exact hv)
    exact he.tendsto.comp h.fields
  choose G P r hmem hG hs hr ht using fun n =>
    middle_hits (h.hits n) (h.down n)
  have H : ChamberFlightConvergence.Returns q h.a G false P r :=
    ⟨fun n => (h.hits n).zero,hs,hG,hr,Eventually.of_forall ht⟩
  have hd := h.positive
  have hz : ChamberFlightGap.Clear false h.chart h.src := by
    intro z hz hx he
    have hi := slope_neg h.chart (h.range.bounds hq) hz (.inl hx)
    have hg := (axis_zero h.range he).2.2.2.1
    exact h.range.same he h.zero hz h.upper
      (hg.symm ▸ (mul_pos_of_neg_of_neg (neg_neg_of_pos hz) hi).le) hd.le
  have hgap : ChamberFlightGap.lesser false h.chart < ChamberFlightGap.greater false h.chart := by
    change -h.chart.k*h.chart.C < h.chart.γ
    have ht : 0<h.chart.θ := h.range.theta
    rw [Saddle.theta_eq] at ht
    linarith only [(lt_div_iff₀ (show 0<h.chart.k from h.range.k_pos)).mp (show -h.chart.C<h.chart.γ/h.chart.k by linarith only [ht])]
  let b (n : ℕ) := launch (h.a n) (h.x n)
  rcases ChamberFlightConvergence.sequence H hc h.marks
    ⟨h.range.pos,hq,h.range.right⟩ hd hgap hz with hu|hu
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
    refine ⟨id,strictMono_id,0,.inl rfl,?_⟩
    simpa [b,launch] using (hbt.sub h.marks.fst_nhds).mono_left tail_le
  obtain ⟨_,_,L,hL,U,φ,J,_⟩ := hu
  have hnear (V : Set Plane) (ho : IsOpen V) (hs : Set.range U.z⊆V) :
      ∀ᶠ n in (tail:Filter ℕ), b (φ n)∈V := by
    filter_upwards [(J.limit.eventually_subset ho hs).filter_mono tail_le] with n hn
    rw [(hL (φ n)).1] at hn
    exact hn (hmem _)
  obtain ⟨D,hD⟩ := U.compact.isBounded.subset_ball (0:Plane)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:Plane) D).ultrafilter_le_nhds' (tail.map (b ∘ φ))
    ((hnear _ Metric.isOpen_ball hD).mono fun _ h => Metric.ball_subset_closedBall h)
  change Tendsto (fun n => b (φ n)) tail (𝓝 x) at hx
  have hxU : x∈Set.range U.z := by
    by_contra hm
    obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (U.compact.isClosed.isOpen_compl.mem_nhds hm)
    have hh : Set.range U.z⊆(Metric.closedBall x (d/2))ᶜ := by
      intro w hw h'
      exact hs (Metric.closedBall_subset_ball (half_lt_self hd) h') hw
    obtain ⟨n,hn,hg⟩ := ((hnear _ Metric.isClosed_closedBall.isOpen_compl hh).and
      (hx.eventually (Metric.ball_mem_nhds _ (half_pos hd)))).exists
    exact hn (Metric.ball_subset_closedBall hg)
  let c := x.1-h.src.1
  have hm := (h.marks.comp J.limit.mono.tendsto_atTop).mono_left tail_le
  have ht : Tendsto (fun n => (h.x (φ n))) tail (𝓝 c) := by
    simpa [b,c,launch] using hx.fst_nhds.sub hm.fst_nhds
  have hy : x.2=h.src.2 := tendsto_nhds_unique (by simpa [b,launch] using hx.snd_nhds) hm.snd_nhds
  have ha : launch h.src c=x := by ext <;> simp [launch,c,hy]
  have hpos : 0<c := by
    have hv := ge_of_tendsto ht (Eventually.of_forall fun n => (h.hits (φ n)).ray.pos.le)
    rcases hv.eq_or_lt with he|he
    swap;exact he
    rw [←he] at ha
    have hzero : h.chart.field.eval x=0 := by rw [←ha];simpa [launch,show ((0,0):Plane)=0 from rfl] using h.zero
    obtain ⟨t,ht⟩ := hxU
    exact (U.regular t (ht.symm ▸ hzero)).elim
  obtain ⟨_,_,hu⟩ := J.returns
  have hp := hu.periodic
  have hr := disk_return hp J.enclosed h.zero (horiz _) hpos (ha.symm ▸ hxU) c ⟨hpos,le_rfl⟩
  have hd := periodic_fixed hp J.enclosed h.zero (horiz _) hpos (ha.symm ▸ hxU)
  exact ⟨φ,J.limit.mono,c,.inr ⟨h.zero,h.upper,hr,hd⟩,ht⟩

end Light
end Chambers.Ascend.Basin

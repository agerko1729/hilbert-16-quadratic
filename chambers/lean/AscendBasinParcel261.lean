import AscendBasinMarch261

/-! Variable angular convergence of marked stacks.
The middle return cannot be lost at infinity or at a
finite saddle if the limiting index is positive. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
open Bautin (model)
open Chambers.Ascend.Basin.Peak (tail tail_le)

theorem mark_sequence {p : Params} {q : ℕ → Params} {a : ℕ → Plane}
    (hh : Area p) (hv : Tendsto (fun n => model (q n)) atTop (𝓝 (model p)))
    (he : ∀ n,(q n).field.eval (a n)=0) :
    ∃ m : Plane, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 m) := by
  have hf := leading_of_good_infinity hh.infinity
  obtain ⟨R,_,hR⟩ := Zeros.uniform_bound hf
  have hd := hv.eventually hR
  have hb : ∀ᶠ n in atTop, a n∈Metric.closedBall 0 R := by
    filter_upwards [hd] with n hn
    apply hn
    exact (evalu _ _).symm.trans (he n)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  let k (n : ℕ) := n+N
  have hk : StrictMono k := fun i j hij => Nat.add_lt_add_right hij N
  have hs (n : ℕ) : (a ∘ k) n∈Metric.closedBall 0 R := hN (k n) (Nat.le_add_left _ _)
  obtain ⟨x,_,φ,hφ,hl⟩ := (isCompact_closedBall (0:Plane) R).tendsto_subseq hs
  exact ⟨x,k ∘ φ,hk.comp hφ,hl⟩

structure Parcel where
  chart : Params
  src : Plane
  range : Area chart
  v : ℕ → Params
  a : ℕ → Plane
  fields : Tendsto (fun n => code (v n)) atTop (𝓝 (code chart))
  marks : Tendsto a atTop (𝓝 src)
  members : ∀ n,model (v n)∈U
  nests : ∀ n,Stack (v n) (a n)
  sink : ∀ n,(v n).field.trace (a n)<0

namespace Parcel
variable (h : Parcel)

theorem lands : Tendsto (fun n => (model (h.v n),h.a n)) atTop (𝓝 (model h.chart,h.src)) :=
  ((model_cont (v:=code h.chart) h.range.toIndex).tendsto.comp h.fields).prodMk_nhds h.marks

theorem zero : h.chart.field.eval h.src=0 := by
  have hc : Continuous (fun z : Coeff × Plane => vel z.1 z.2) := by unfold vel hom;fun_prop
  rw [evalu]
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.comp h.lands) ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((evalu _ _).symm.trans (h.nests n).low.zero).symm)
theorem upper : 0<h.src.2 :=
  lt_of_le_of_ne (ge_of_tendsto h.marks.snd_nhds (Eventually.of_forall (fun n => (h.nests n).low.pos.le)))
    (axis_zero h.range h.zero).1.symm

theorem tr_le : h.chart.field.trace h.src≤0 := by
  rw [trace]
  exact le_of_tendsto (Zeros.tr_continuous.continuousAt.tendsto.comp h.lands)
    (Eventually.of_forall (fun n => by simpa [←trace] using (h.sink n).le))

theorem positive : 0<h.chart.field.det h.src := by
  by_cases he : h.chart.field.trace h.src=0
  · obtain ⟨hm,hu⟩ := h.range.at_vertex h.zero h.upper he
    rw [hm];exact hu.positive
  have ht := Zeros.tr_continuous.continuousAt.tendsto.comp h.lands
  have hd := Zeros.det_continuous.continuousAt.tendsto.comp h.lands
  have hb : (tr (model h.chart) h.src)^2≤4*det (model h.chart) h.src :=
    le_of_tendsto_of_tendsto (ht.pow 2) (hd.const_mul 4)
      (Eventually.of_forall (fun n => by
        simp only [Function.comp_apply,←field_trace,←field_det,model_field]
        exact (h.nests n).good.2.le))
  rw [←field_trace,←field_det,model_field] at hb
  linarith only [hb,sq_pos_of_ne_zero he]

def LimitRoot (r : ℝ) := (r=0 ∧ h.chart.field.trace h.src=0) ∨ Cross h.chart h.src r

theorem mid_tight (hq : 0<h.chart.q) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (c : ℝ), h.LimitRoot c ∧
      Tendsto (fun n => (h.nests (φ n)).c) tail (𝓝 c) := by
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
    middle_hits (h.nests n).mid (slopes (h.nests n) (h.members n) (h.sink n)).2.1.le
  have H : ChamberFlightConvergence.Returns q h.a G false P r :=
    ⟨fun n => (h.nests n).low.zero,hs,hG,hr,Eventually.of_forall ht⟩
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
  let b (n : ℕ) := launch (h.a n) (h.nests n).c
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
    refine ⟨id,strictMono_id,0,.inl ⟨rfl,hu.1⟩,?_⟩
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
  have ht : Tendsto (fun n => (h.nests (φ n)).c) tail (𝓝 c) := by
    simpa [b,c,launch] using hx.fst_nhds.sub hm.fst_nhds
  have hy : x.2=h.src.2 := tendsto_nhds_unique (by simpa [b,launch] using hx.snd_nhds) hm.snd_nhds
  have ha : launch h.src c=x := by ext <;> simp [launch,c,hy]
  have hpos : 0<c := by
    have hv := ge_of_tendsto ht (Eventually.of_forall fun n => (h.nests (φ n)).mid.ray.pos.le)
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

end Parcel
end Chambers.Ascend.Basin
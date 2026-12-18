import AscendBasinStop261

/-! Minimize damping over positive forces and approximate
slice minima diagonally. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open Bautin (model)
open Peak (tail tail_le)
variable {p : Params}

structure Occurrence (p : Params) extends Parcel where
  minimum : ∀ r,Wedge p r → chart.A≤r.A
  present : ∀ n,Wedge p (v n)
  inside : code chart∈container p
  nearby : Tendsto (fun n => Metric.infDist ((model (v n),a n),(nests n).c) stops) atTop (𝓝 0)

theorem occurrence (h : Win p) (hq : 0<p.q) (hc : 0<p.C) : Nonempty (Occurrence p) := by
  obtain ⟨x,hx,h₀⟩ := bottom_peak h hq hc
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp hx
  let e := fun n : ℕ => (1/2:ℝ)^n
  have he : Tendsto e atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose r a s hw hv ht he' using fun n => Wedge.around_stop (r:=form (u n)) (hu n) hq hc (show 0<e n by unfold e;positivity)
  have hh := squeeze_zero (fun n => Metric.infDist_nonneg (x:=((model (r n),a n),(s n).c)) (s:=stops))
    (fun n => (he' n).le) he
  obtain ⟨z,hz,φ,hφ,hl⟩ := (compact_container p).tendsto_subseq (fun n => (hw n).contains hq hc)
  let b := form z
  have hi : Index b := container_index h hq hc hz
  have hd : Area b := Area.closed (q:=r ∘ φ) hi hl (Eventually.of_forall fun n => (hw (φ n)).won.2.1)
  have hland : Tendsto (fun n => model (r (φ n))) atTop (𝓝 (model b)) :=
    (model_cont hi).tendsto.comp hl
  have hb : b.A≤x.2.1 := le_of_tendsto_of_tendsto hl.snd_nhds.fst_nhds
    (hu'.snd_nhds.fst_nhds.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => hv (φ n))
  obtain ⟨m,ψ,hψ,hm⟩ := mark_sequence (a:=a ∘ φ) hd hland (fun n => (s (φ n)).low.zero)
  let χ := φ ∘ ψ
  let t : Parcel := ⟨b,m,hd,r ∘ χ,a ∘ χ,hl.comp hψ.tendsto_atTop,hm,
    fun n => (hw (χ n)).won.1,fun n => s (χ n),fun n => ht (χ n)⟩
  exact ⟨⟨t,fun r hr => hb.trans (h₀ (code r) hr),fun n => hw (χ n),hz,hh.comp (hφ.comp hψ).tendsto_atTop⟩⟩

theorem Occurrence.stopped (h : Occurrence p) {φ : ℕ → ℕ} {c : ℝ} (hφ : StrictMono φ)
    (hc : Tendsto (fun n => (h.nests (φ n)).c) tail (𝓝 c)) :
    ((model h.chart,h.src),c)∈stops := by
  have he := (h.nearby.comp hφ.tendsto_atTop).mono_left tail_le
  have hf := ((h.toParcel.lands.comp hφ.tendsto_atTop).mono_left tail_le).prodMk_nhds hc
  have hh := tendsto_nhds_unique ((Metric.continuous_infDist_pt stops).continuousAt.tendsto.comp hf) he
  apply stays_stopped h.toParcel.zero
  exact (Metric.mem_closure_iff_infDist_zero stops_present).mpr hh

end Chambers.Ascend.Basin
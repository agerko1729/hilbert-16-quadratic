import AscendBasinLand261

/-! The second and third roots cannot shrink together
with the first at an ordinary weak focus. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles One.Stable Confinement Focus.General
open Bautin (model)
open Chambers.Ascend.Basin.Peak (tail tail_le)

namespace Parcel
variable (h : Parcel)

def subseq (φ : ℕ → ℕ) (hs : StrictMono φ) : Parcel :=
  { h with
    v:=h.v ∘ φ, a:=h.a ∘ φ, fields:=h.fields.comp hs.tendsto_atTop,
    marks:=h.marks.comp hs.tendsto_atTop, members:=fun n => h.members (φ n),
    nests:=fun n => h.nests (φ n),sink:=fun n => h.sink (φ n) }

def arrival (n : ℕ) := (model (h.v n),h.a n)
theorem tail_lands : Tendsto h.arrival tail (𝓝 (model h.chart,h.src)) :=
  h.lands.mono_left tail_le
theorem origin_zero : vel (model h.chart) h.src=0 := (evalu _ _).symm.trans h.zero
theorem origin_det : 0<det (model h.chart) h.src :=
  by rw [←field_det,model_field];exact h.positive
theorem origin_trace (ht : h.chart.field.trace h.src=0) : tr (model h.chart) h.src=0 := (trace _ _).symm.trans ht

variable {h} (ht : h.chart.field.trace h.src=0)
include ht in
theorem contracts {R : ℝ} (hr : 0<R) {r : ℕ → ℝ} (ha : Tendsto r tail (𝓝 0))
    (hc : ∀ n, Cross (h.v n) (h.a n) (r n)) :
    ∀ᶠ n in (tail:Filter ℕ), Set.range (hc n).L.z ∈ Chambers.Hopf.small (h.arrival n).1 (h.a n) R := by
  have ht := Chambers.Hopf.zeroTrace (h.origin_trace ht) h.origin_det
  obtain ⟨δ,hδ,hh⟩ := shrinks ht hr
  have hs : Continuous (fun w : Plane × ℝ => launch w.1 w.2) := by unfold launch;fun_prop
  have ha' : Tendsto (fun n => launch (h.a n) (r n)) tail (𝓝 h.src) := by
    have hk := (hs.tendsto (h.src,0)).comp ((h.marks.mono_left tail_le).prodMk_nhds ha)
    simpa [Function.comp_def,launch,show ((0,0):Plane)=0 from rfl] using hk
  filter_upwards [((Chambers.Hopf.params.tendsto _).comp h.tail_lands).eventually hh,
    ha'.eventually (Metric.ball_mem_nhds _ hδ)] with n hn hs
  simp only [Function.comp_apply,arrival,model_field,Flow.field_coefficients] at hn
  simp only [Chambers.Hopf.small,arrival,model_field]
  exact ⟨(hc n).periodic,hn (horiz _) (hc n).zero _ (hc n).periodic (hc n).surrounds
    ⟨_,(hc n).launch_mem,hs⟩⟩

include ht in
theorem survives {x : ℝ} (hx : h.LimitRoot x)
    (hr : Tendsto (fun n => (h.nests n).c) tail (𝓝 x)) (hn : Chambers.Hopf.first (model h.chart) h.src≠0) :
    Cross h.chart h.src x := by
  have hz := Chambers.Hopf.zeroTrace (h.origin_trace ht) h.origin_det
  have hc : D4 (mode (field (model h.chart)) h.src)≠0 := right_ne_zero_of_mul hn
  obtain ⟨R,hR,hh⟩ := Chambers.Hopf.upper (order hz (F4 _) hc) hz h.origin_zero
  rcases hx with ⟨hm,_⟩|hm
  · have hg := hm ▸ hr
    have hl := squeeze_zero (fun n => (h.nests n).low.ray.pos.le) (fun n => (h.nests n).lc.le) hg
    obtain ⟨n,h₁,h₂,h₃⟩ := ((h.tail_lands.eventually hh).and ((contracts ht hR hl
      (fun n => (h.nests n).low)).and (contracts ht hR hg (fun n => (h.nests n).mid)))).exists
    have he' : vel (h.arrival n).1 (h.arrival n).2=0 := (evalu _ _).symm.trans (h.nests n).low.zero
    have hu := Set.encard_le_one_iff_subsingleton.mp (h₁ he')
    exact (Last.separated (h.nests n).low (h.nests n).mid (h.nests n).lc.ne (hu h₂ h₃)).elim
  exact hm

end Parcel

namespace Peak
variable {p : Params} {E : ℝ} (h : Peak p E)
def parcel : Parcel :=
  ⟨h.chart,h.src,h.range,fun n => fit p (h.v n),h.a,tendsto_const_nhds.prodMk_nhds h.fields,h.marks,
    fun n => (h.members n).2.2.1.target_mem,h.nests,h.sink⟩

theorem holds {c : ℝ} (hc : h.LimitRoot c) (ht : Tendsto (fun n => (h.nests n).c) tail (𝓝 c))
    (hn : h.chart.field.trace h.src=0 → Hopf.first (model h.chart) h.src≠0) : Cross h.chart h.src c := by
  by_cases he : h.chart.field.trace h.src=0
  · exact Parcel.survives (h:=h.parcel) he hc ht (hn he)
  exact hc.resolve_left (fun e => he e.2)

end Peak
end Chambers.Ascend.Basin
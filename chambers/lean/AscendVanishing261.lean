import AscendTerminal261
import FourCycles.Shrinking

/-! Count the collapsing positive rays at the extremal weak mark. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Last
open FourCycles One.Stable Confinement
open FourCycles.Focus.General (D4 F4 mode order)
open Bautin (model)
variable {p : Params} {E : ℝ} (h : Last p E) (hp : OneSide p) (he : E≤3*p.C)

def arrival (n : ℕ) := (model (fit p (h.v n)),h.a n)
theorem lands : Tendsto h.arrival tail (𝓝 (model h.chart,h.src)) :=
  ((fit_cont p).continuousAt.tendsto.comp h.near).prodMk_nhds h.src_lim
theorem origin_zero : vel (model h.chart) h.src=0 := (evalu _ _).symm.trans h.zero
theorem origin_det : 0<det (model h.chart) h.src :=
  h.box.pure h.range h.left _ h.origin_zero
include hp he in
theorem origin_trace : tr (model h.chart) h.src=0 := (trace _ _).symm.trans (h.weak hp he)

variable {h}
include hp he in
theorem contracts {R : ℝ} (hr : 0<R) {r : ℕ → ℝ} (ha : Tendsto r tail (𝓝 0))
    (hc : ∀ n, Cross (fit p (h.v n)) (h.a n) (r n)) :
    ∀ᶠ n in (tail:Filter ℕ), Set.range (hc n).L.z ∈ Chambers.Hopf.small (h.arrival n).1 (h.a n) R := by
  have ht := Chambers.Hopf.zeroTrace (h.origin_trace hp he) h.origin_det
  obtain ⟨δ,hδ,hh⟩ := shrinks ht hr
  have hs : Continuous (fun w : Plane × ℝ => launch w.1 w.2) := by unfold launch;fun_prop
  have ha' : Tendsto (fun n => launch (h.a n) (r n)) tail (𝓝 h.src) := by
    have hk := (hs.tendsto (h.src,0)).comp (h.src_lim.prodMk_nhds ha)
    simpa [Function.comp_def,launch,show ((0,0):Plane)=0 from rfl] using hk
  filter_upwards [((Chambers.Hopf.params.tendsto _).comp h.lands).eventually hh,
    ha'.eventually (Metric.ball_mem_nhds _ hδ)] with n hn hs
  simp only [Function.comp_apply,arrival,model_field,Flow.field_coefficients] at hn
  simp only [Chambers.Hopf.small,arrival,model_field]
  exact ⟨(hc n).periodic,hn (horiz _) (hc n).zero _ (hc n).periodic (hc n).surrounds
    ⟨_,(hc n).launch_mem,hs⟩⟩

theorem separated {m : Plane} {x y : ℝ} (a : Cross p m x) (b : Cross p m y) (he : x≠y) :
    Set.range a.L.z ≠ Set.range b.L.z :=
  fun e => he (NestAnnulus.unique_hit b.L (horiz p) b.zero b.surrounds
      a.ray.pos b.ray.pos (e ▸ a.launch_mem) b.launch_mem)

include hp he in
theorem Radii.survives (s : h.Radii) (hn : Chambers.Hopf.first (model h.chart) h.src≠0) :
    Cross h.chart h.src s.c := by
  have hz := Chambers.Hopf.zeroTrace (h.origin_trace hp he) h.origin_det
  have hc : D4 (mode (field (model h.chart)) h.src)≠0 := right_ne_zero_of_mul hn
  obtain ⟨R,hR,hh⟩ := Chambers.Hopf.upper (order hz (F4 _) hc) hz h.origin_zero
  rcases s.mid with ⟨hm,_⟩|hm
  · have hl : s.l=0 := le_antisymm (s.lc.trans_eq hm)
      (s.low.elim (fun hr => hr.1.ge) (fun hr => hr.ray.pos.le))
    obtain ⟨n,h₁,h₂,h₃⟩ := ((h.lands.eventually hh).and ((contracts hp he hR (hl ▸ s.ll)
      (fun n => (h.nests n).low)).and (contracts hp he hR (hm ▸ s.cc) (fun n => (h.nests n).mid)))).exists
    have he' : vel (h.arrival n).1 (h.arrival n).2=0 := (evalu _ _).symm.trans (h.nests n).low.zero
    have hu := Set.encard_le_one_iff_subsingleton.mp (h₁ he')
    exact (separated (h.nests n).low (h.nests n).mid (h.nests n).lc.ne (hu h₂ h₃)).elim
  exact hm

end Chambers.Ascend.Last

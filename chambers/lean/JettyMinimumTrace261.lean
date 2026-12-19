import JettyCrossing261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Ascend.Basin.Peak (tail tail_le)
open Vale (Pin Core Above)
variable {a:Patch→Plane}
namespace Arrival
open Crest.Transfer (Input first step advance)
variable (w:Arrival p)
open Vale (echo straight raise)
variable {d:Base} {u:ℝ}
theorem weak (hq:w.chart.q<0):w.chart.field.trace w.src=0:=by
  apply w.tr_le.eq_of_not_lt
  intro ht
  obtain ⟨J,hj,hJ⟩:=w.fence ht
  obtain ⟨a,ha⟩:=w.graph
  obtain ⟨k,P,⟨d,hd,hd'⟩,⟨e,he,he'⟩⟩:=w.choices hq ht ha
  have hh:∀ᶠ n in (tail:Filter ℕ),flank false (P.gap (code (w.v n))) ∨ flank true (P.gap (code (w.v n))):=
    Eventually.of_forall fun n=>le_total (P.gap (code (w.v n))) 0
  rcases tail.eventually_or.mp hh with hl|hr
  · exact w.crossing (b:=false) P hd' hq ht ha hj hJ hd hl
  exact w.crossing (b:=true) P he' hq ht ha hj hJ he hr
end Arrival
theorem minimum_trace (hp:LeastSide p) (ht:p.field.trace m<0) (h:Corners.Loaded 2 (model p) m):
    ∃ w:Arrival p,w.chart.field.trace w.src=0:=by
  obtain ⟨v⟩:=pair h ht
  obtain ⟨w⟩:=arrival hp v
  exact ⟨w,w.weak (w.equal.1.symm ▸ hp.right)⟩
end Chambers.Jetty
import AscendWideSeptic261
import AscendCounts261

/-! The only obstruction to reaching the cleared order-three
locus in the larger saddle chart is a mixed circuit at the
maximum of the damping-root coordinate. For four cycles
the other charts are already excluded. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight)
open Chambers.Affine
variable {p : Params} {m : Plane} {x : U} {E : ℝ}

theorem WideLast.attach (h : WideLast p E) (hp : LargerSide p) (he : E≤3*p.C)
    (hc : h.Clear) (hjoin : JoinedIn U x.val (reflect (model p))) :
    ConnectedComponents.mk x∈Bautin.attached := by
  obtain ⟨hs,h₁,h₂,h₃⟩ := h.septic hp he hc
  apply Bautin.attached_of_reach (mirror_cleared _ _ hs (ascending _ _ h.upper) h₁ h₂ h₃)
  apply mem_closure_of_tendsto ((reverseY_cont.tendsto _).comp h.lands)
  apply Eventually.of_forall
  intro n
  have hh := (h.members n).2.2.1
  exact ⟨mirror_fired _ _ ((h.nests n).larger_fired (h.mirror n hp) hh.target_mem)
    (ascending _ _ (h.nests n).low.pos), hjoin.trans (reflected_path _ hh)⟩

def WideLast.blocked (h : WideLast p E) :=
  Nonempty (Flight h.chart) ∨ Nonempty (Flight h.chart.flipped)

theorem WideLast.alternative (h : WideLast p E) (hp : LargerSide p) (he : E≤3*p.C)
    (hj : JoinedIn U x.val (reflect (model p))) :
    ConnectedComponents.mk x∈Bautin.attached ∨ h.blocked := by
  by_cases hc : h.Clear
  · exact .inl (h.attach hp he hc hj)
  exact .inr (h.range.circuit_emits (h.box.pure h.range h.left) (not_not.mp hc))

theorem WideLast.totals (h : WideLast p E) (hj : JoinedIn U x.val (reflect (model p))) (n : ℕ) :
    (fit p (h.v n)).field.cycles.encard=p.field.cycles.encard :=
  (reflected_total (hj.trans (reflected_path _ (h.members n).2.2.1))).trans (reflected_total hj).symm

theorem four_reduced (hz : (x.val,m)∈Bautin.Lane) (ha : angularTag x.val=3)
    (hn : (field x).cycles.encard=4) (hf : ConnectedComponents.mk x∉Bautin.attached) :
    ∃ p : Params, LargerSide p ∧ p.field.cycles.encard=4 ∧
      JoinedIn U x.val (reflect (model p)) ∧
      ∀ E, E≤3*p.C → E≤p.e → ∃ h : WideLast p E, h.blocked ∧
        ∀ n, (fit p (h.v n)).field.cycles.encard=4 := by
  obtain ⟨p,a,⟨s⟩,hp,hb,ht,hj⟩ := four_frame hz ha hn
  refine ⟨p,hp,ht,hj,?_⟩
  intro E he he'
  obtain ⟨h⟩ := wide_maximize hp s hb ((reflect_U _).mp hj.target_mem) he'
  exact ⟨h,(h.alternative hp he hj).resolve_left hf,fun n => (h.totals hj n).trans ht⟩

end Chambers.Ascend

import CubicLabel261
import SectorLower261
import OrbitLayer261

/-! Distinct occupied chambers with exactly one cycle.
The last two bits apply only to the two-source configuration. -/
open Function
noncomputable section
namespace Chambers.OneOrbit
open Chambers.Affine
variable {s : ℝ}

abbrev Label := (Profile × Bool) × Bool × Bool
def bit (q : Profile) (g : Prop) : Bool := by
  classical
  exact if q.2 = (2,2,0) ∧ g then true else false

def label (x : sourceFields s equalCounts) : Label :=
  let v := Sector.view x
  (v,bit v.1 (Wall.mark false x),bit v.1 (v.1.1 = 3 ∧ Wall.mark true x))

theorem invariant {x y : sourceFields s equalCounts} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    label x = label y := by
  unfold label
  rw [Sector.view_eq h,Wall.invariant false h,Wall.invariant true h]

def attained (s : ℝ) (r : Label) :=
  ∃ x : sourceFields s equalCounts, label x = r ∧ sizes x 0 = (1,1)

theorem ordinary {v : Profile × Bool} (h : ∃ x : sourceFields s equalCounts,
    Sector.view x = v ∧ sizes x 0 = (1,1)) (hn : v.1.2 ≠ (2,2,0)) :
    attained s (v,false,false) := by
  obtain ⟨x,hx,hc⟩ := h
  exact ⟨x,by simp [label,hx,bit,hn],hc⟩

theorem baseline {q : Profile} (hq : Double.newborn q) (ho : q.1 = 1)
    (hn : q.2 ≠ (2,2,0)) : attained 1 ((q,false),false,false) := by
  have he : Double.sign q = 1 := by simp [Double.sign,ho]
  unfold Double.newborn at hq
  rw [he] at hq
  obtain ⟨x,hx⟩ := hq
  have h₁ : q ≠ (3,1,2,1) := by intro h; rw [h] at ho; contradiction
  have h₂ : q ≠ (3,2,1,1) := by intro h; rw [h] at ho; contradiction
  apply ordinary _ hn
  exact ⟨x,by simp [Sector.view,Sector.flag,hx,h₁,h₂],congrArg Prod.snd hx⟩

theorem pair {n : ℕ} {j k : Bool} (h : Wall.result s n j k) (h₀ : n ≠ 3 → k = false) :
    attained s (((n,2,2,0),false),j,k) := by
  obtain ⟨x,hx,hj,hk⟩ := h
  have hh : n = 3 ∧ Wall.mark true x ↔ k = true := by
    by_cases he : n = 3
    · rw [hk he]; simp [he]
    simp [he,h₀ he]
  refine ⟨x,?_,congrArg Prod.snd hx⟩
  have hv : Sector.view x = ((n,2,2,0),false) := by simp [Sector.view,hx,Sector.flag]
  cases j <;> cases k <;> simp [label,hv,bit,hj,hh]

def data0 : Fin 7 → Label := ![
  (((1,0,2,0),false),false,false),
  (((1,1,1,0),false),false,false),
  (((1,1,2,1),false),false,false),
  (((1,1,3,0),false),false,false),
  (((1,2,1,1),false),false,false),
  (((1,2,2,0),false),false,false),
  (((1,2,2,0),false),true,false)]

set_option maxRecDepth 4800 in
theorem distinct0 : Injective data0 := by unfold Injective data0; decide +kernel

theorem realized0 (i : Fin 7) : attained 1 (data0 i) := by
  fin_cases i
  · exact baseline Double.Witness.row0.both.1 rfl (by decide +kernel)
  · exact baseline Double.Witness.row1.both.1 rfl (by decide +kernel)
  · exact baseline Double.Witness.row2.both.1 rfl (by decide +kernel)
  · exact baseline Double.Witness.row3.both.1 rfl (by decide +kernel)
  · exact baseline Double.Witness.row4.both.1 rfl (by decide +kernel)
  · exact pair Wall.row5 (by simp)
  · exact pair Wall.row16 (by simp)

theorem one : 7 ≤ bins 1 equalCounts (1,1) :=
  layer_lower label (fun _ _ h => invariant h) 7 data0 distinct0 realized0


def data1 : Fin 14 → Label := ![
  (((3,0,2,0),false),false,false),
  (((3,1,1,0),false),false,false),
  (((3,1,2,1),false),false,false),
  (((3,2,1,1),false),false,false),
  (((3,3,1,0),false),false,false),
  (((3,0,1,1),false),false,false),
  (((3,1,3,0),false),false,false),
  (((3,1,1,2),false),false,false),
  (((3,1,2,1),true),false,false),
  (((3,2,1,1),true),false,false),
  (((3,2,2,0),false),false,false),
  (((3,2,2,0),false),true,false),
  (((3,2,2,0),false),false,true),
  (((3,2,2,0),false),true,true)]

set_option maxRecDepth 4800 in
theorem distinct1 : Injective data1 := by unfold Injective data1; decide +kernel

theorem realized1 (i : Fin 14) : attained (-1) (data1 i) := by
  fin_cases i
  · exact ordinary (Sector.realized 0) (by decide +kernel)
  · exact ordinary (Sector.realized 1) (by decide +kernel)
  · exact ordinary (Sector.realized 2) (by decide +kernel)
  · exact ordinary (Sector.realized 3) (by decide +kernel)
  · exact ordinary (Sector.realized 5) (by decide +kernel)
  · exact ordinary (Sector.realized 6) (by decide +kernel)
  · exact ordinary (Sector.realized 7) (by decide +kernel)
  · exact ordinary (Sector.realized 8) (by decide +kernel)
  · exact ordinary (Sector.realized 9) (by decide +kernel)
  · exact ordinary (Sector.realized 10) (by decide +kernel)
  · exact pair Wall.row17 (by simp)
  · exact pair Wall.row14 (by simp)
  · exact pair Wall.row15 (by simp)
  · exact pair CubicWitness.realized (by simp)

theorem three : 14 ≤ bins (-1) equalCounts (1,1) :=
  layer_lower label (fun _ _ h => invariant h) 14 data1 distinct1 realized1

theorem lower : 113 ≤ B2 := by
  rw [count_decomposition]
  calc
    (113:Cardinal.{0}) = 25 + 4*(7+14) + 2*(2+0) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact Extreme.Witness.empty_lower
      · exact one.trans bins_le
      · exact three.trans bins_le
      · exact ShiGeometry.two
      · exact bot_le

end Chambers.OneOrbit

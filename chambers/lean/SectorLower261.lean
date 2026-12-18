import ExtremeSector261
import DoubleSector261
import Encoded261

open Function
noncomputable section
namespace Chambers.Sector
open Chambers.Affine

theorem test_sector {p : Extreme.Params} {w l : ℝ} {q : Profile} (h : Extreme.Test p w l q)
    (he : Double.sign q = -1) :
    ∃ y : sourceFields (-1) equalCounts, Hopf.row y = (q,1,1) ∧
      (detects split y 0 ↔ detects split (Extreme.form p) (Extreme.point w)) :=
  marked_split h.clean (Hopf.cubic h.zero h.trace h.positive h.weak.ne) h.weak h.axis h.lifted he

def flag (q : Profile) (P : Prop) : Bool := by
  classical
  exact if (q=(3,1,2,1) ∨ q=(3,2,1,1)) ∧ P then true else false

def view {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop} (y : sourceFields s Q) :=
  ((Hopf.row y).1, flag (Hopf.row y).1 (detects split y 0))

theorem view_eq {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop} {x y : sourceFields s Q}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    view x = view y := by unfold view; rw [Hopf.row_eq h,invariant h]

def labels : Fin 11 → Profile × Bool := ![
  ((3,0,2,0),false),((3,1,1,0),false),((3,1,2,1),false),((3,2,1,1),false),
  ((3,2,2,0),false),((3,3,1,0),false),((3,0,1,1),false),((3,1,3,0),false),
  ((3,1,1,2),false),((3,1,2,1),true),((3,2,1,1),true)]

theorem injective : Injective labels := by unfold Injective labels; decide +kernel

def row (b : Profile × Bool) : Prop :=
  ∃ y : sourceFields (-1) equalCounts, view y = b ∧ sizes y 0 = (1,1)

theorem realized (i : Fin 11) : row (labels i) := by
  have ordinary (j : Fin 9) (h₁ : Extreme.Witness.profiles j ≠ (3,1,2,1))
      (h₂ : Extreme.Witness.profiles j ≠ (3,2,1,1)) : row (Extreme.Witness.profiles j,false) := by
    obtain ⟨y,hy⟩ := Extreme.Witness.realized j
    exact ⟨y,by simp [view,hy,flag,h₁,h₂],congrArg Prod.snd hy⟩
  have extra {q : Profile} {P : Prop}
      (ha : ∃ y : sourceFields (-1) equalCounts, Hopf.row y = (q,1,1) ∧ (detects split y 0 ↔ P)) :
      row (q,flag q P) := by
    obtain ⟨y,hy,h⟩ := ha
    exact ⟨y,by simp only [view,hy,h],congrArg Prod.snd hy⟩
  fin_cases i
  · exact ordinary 0 (by decide +kernel) (by decide +kernel)
  · exact ordinary 1 (by decide +kernel) (by decide +kernel)
  · simpa [flag,labels,Extreme.Witness.uncut] using
      extra (test_sector Extreme.Witness.row2 rfl)
  · simpa [flag,labels,Double.Witness.uncut] using
      extra Double.Witness.row13.sector
  · exact ordinary 4 (by decide +kernel) (by decide +kernel)
  · exact ordinary 5 (by decide +kernel) (by decide +kernel)
  · exact ordinary 6 (by decide +kernel) (by decide +kernel)
  · exact ordinary 7 (by decide +kernel) (by decide +kernel)
  · exact ordinary 8 (by decide +kernel) (by decide +kernel)
  · simpa [flag,labels,Extreme.Witness.cut] using
      extra (test_sector Extreme.Witness.row5 rfl)
  · simpa [flag,labels,Double.Witness.cut] using
      extra Double.Witness.row12.sector
    
theorem eleven : 11 ≤ countOne (-1) := by
  apply Hopf.encoded_lower view (fun _ _ h => view_eq h) 11 labels injective
  intro i
  obtain ⟨y,h,_⟩ := realized i
  exact ⟨y,h⟩

theorem lower : 97 ≤ B2 := by
  rw [count_decomposition]
  calc
    (97:Cardinal.{0}) = 25 + 4*(6+11) + 2*(2+0) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact Extreme.Witness.empty_lower
      · exact Double.Witness.lower0
      · exact eleven
      · exact ShiGeometry.two
      · exact bot_le

end Chambers.Sector

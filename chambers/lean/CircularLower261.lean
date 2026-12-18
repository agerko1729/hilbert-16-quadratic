import CircularCycle261
import SourceLower261
import ClosedEvents261

/-! Two cyclic chambers modulo the choices of orientation, hence
at least eight distinct occupied components in the full space. -/
open Set Function
noncomputable section
namespace Chambers.Circles
open Chambers.Affine
variable {s : ℝ}

theorem regular (hs : signs s) : sys s ∈ U := (regular_iff _).2 (no_events hs)

theorem realize (hs : signs s) :
    ∃ y : sourceFields 1 equalCounts, signature y = (if s=1 then 2 else 0,1,1) := by
  have hG := cycles_eq hs
  have hp : loop ∈ (field (sys s)).cycles := by simp [hG]
  obtain ⟨p,hm,h⟩ := (FourCycles.disk_marks _).cover hp
  have he : (field (sys s)).nest p = {loop} :=
    Subset.antisymm (fun _ hg => hG.subset hg.1) (singleton_subset_iff.mpr h)
  have hn : sizes (sys s) p = (1,1) := by simp [sizes,hG,he]
  obtain ⟨y,hy⟩ := source_signature (regular hs) hm (tags hs).1 (show equalCounts _ by rw [hn]; rfl)
  exact ⟨y,by rw [hy,hn,(tags hs).2]⟩

theorem two : 2 ≤ countOne 1 := by
  let r : Fin 2 → ℤ × ℕ∞ × ℕ∞ := ![(2,1,1),(0,1,1)]
  have hi : Injective r := by
    intro i j h
    have he := congrArg Prod.fst h
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num [r] at he
  apply source_lower 2 r hi
  intro i
  fin_cases i
  · simpa [r] using realize (s:=1) (.inl rfl)
  · convert realize (s:= -1) (.inr rfl) using 1
    norm_num [r]

theorem eight_occupied : countEmpty + 8 ≤ B2 := by
  rw [count_decomposition]
  have h := two
  calc
    _ = countEmpty + 4*(2+0) + 2*(0+0) := by norm_num
    _ ≤ _ := by gcongr <;> exact bot_le

theorem twenty_three : 23 ≤ B2 := by
  apply le_trans _ eight_occupied
  calc
    (23 : Cardinal.{0}) = 15+8 := by norm_num
    _ ≤ _ := by gcongr; exact empty_fifteen
end Chambers.Circles

import HyperBridge261
import HyperSeeds261

/-! Glue the occupied sectors of the vacant locus across the
axial representatives. The reversed sector remains separate in
the four-root chart. -/
open Set
noncomputable section
namespace Chambers.Duet.Hyper
open Chambers.Chart
variable {f : Coeff} {a : ℝ}

theorem Unit.neg (h : Unit a) : Unit (-a) := by rcases h with rfl|rfl <;> simp [Unit]
theorem Unit.ne (h : Unit a) : a ≠ 0 := by rcases h with rfl|rfl <;> norm_num

theorem large_direct (h : Unit a) : Via large 1 a 1 (-1) := by
  exact bridge easy_large rfl (by norm_num [large,rect]) h.ne
    (by norm_num [Place,R]) (by norm_num [Place,L])

theorem small_direct (h : Unit a) : Via small (-1) a 1 (-1) := by
  exact bridge easy_small rfl (by norm_num [small,rect]) h.ne
    (by norm_num [Place,R]) (by norm_num [Place,L])

theorem large_reverse (h : Unit a) : Via large 1 a (-1) 1 := by
  have hm := vertical_marks a h
  have h₁ : Via (vertical a) 1 a (-1) 1 := by
    apply bridge hm rfl (by norm_num [vertical,rect]) h.ne
    all_goals rcases h with rfl|rfl <;> norm_num [Place]
  have h₂ : Via (vertical a) 1 (-a) 1 (-1) := by
    apply bridge hm rfl (by norm_num [vertical,rect]) h.neg.ne
    all_goals rcases h with rfl|rfl <;> norm_num [Place]
  exact h₁.transport ((large_direct h.neg).joined h₂)

theorem small_positive (h : Unit a) : Via small (-1) a 1 1 := by
  have hm := diagonal_plus (-a) h.neg
  have h₁ : Via (diagonal 1 (-a)) (-1) a 1 1 := by
    apply bridge hm rfl (by norm_num [diagonal,rect]) h.ne
    all_goals rcases h with rfl|rfl <;> norm_num [Place]
  have h₂ : Via (diagonal 1 (-a)) (-1) (-a) 1 (-1) := by
    apply bridge hm rfl (by norm_num [diagonal,rect]) h.neg.ne
    all_goals rcases h with rfl|rfl <;> norm_num [Place]
  exact h₁.transport ((small_direct h.neg).joined h₂)

theorem small_negative (h : Unit a) : Via small (-1) a (-1) (-1) := by
  have hm := diagonal_minus a h
  have h₁ : Via (diagonal (-1) a) (-1) a (-1) (-1) := by
    apply bridge hm rfl (by norm_num [diagonal,rect]) h.ne
    all_goals rcases h with rfl|rfl <;> norm_num [Place]
  have h₂ : Via (diagonal (-1) a) (-1) (-a) 1 (-1) := by
    apply bridge hm rfl (by norm_num [diagonal,rect]) h.neg.ne
    all_goals rcases h with rfl|rfl <;> norm_num [Place]
  exact h₁.transport ((small_direct h.neg).joined h₂)

def reverseData (a : ℝ) : Data := ⟨1/2,-1,1,a,0,-1/2⟩
def reversed (a : ℝ) := (reverseData a).chosen

theorem Unit.valid (h : Unit a) : (reverseData a).Shape := by
  refine ⟨⟨?_,?_,?_,?_,h.ne⟩,.inl ?_,?_,?_,.inl ?_⟩ <;> norm_num [reverseData,Data.Q]

theorem small_reverse (h : Unit a) : Via (reversed a) (-1) a (-1) 1 := by
  have hm := h.valid.nodes
  let w := reverseData a
  have h₁ : w.chosen 3 = 1/2 := by rw [Data.chosen,Tilt.spec w.rectangular]; rfl
  have h₂ : w.chosen 6 = a := by rw [Data.chosen,Tilt.spec w.rectangular]; rfl
  refine ⟨w.chosen,JoinedIn.refl hm.regular,hm.vacant,hm.form,?_,?_,_,_,hm.pair,?_,?_⟩
  · rw [h₁]; norm_num
  · rw [h₂]; exact mul_self_pos.mpr h.ne
  · norm_num [Data.p,reverseData,pt]
  norm_num [Data.q,reverseData,pt]

end Chambers.Duet.Hyper

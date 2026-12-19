import AscendValePivot261
import AscendValeTilt261
import AscendValeShift261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles Joint
open Shelf (grade)

theorem powers (h : Mark p) {i : ℝ} (hi : 0 ≤ i) (hg : 0<grade p) : 0<press p i :=
  div_pos hg (mul_pos (add_pos zero_lt_one h.toArea.pos) (add_pos_of_pos_of_nonneg h.toArea.pos hi))

theorem win_pressure {g : Joint.Maps} {D : Point → ℝ} {u : Point} (hm : Joint.Regular g p D u)
    (h : Mark p) (hu : u.2=base p) (hz : D u=0) (hr : col D rad u=0)
    {i : ℝ} (hi : 0 ≤ i) (hg : 0<grade p) : 0<col D (0,wind p i) u := by
  rw [frame h hi]
  have he := unforced hm hz hr h hu
  have hs := strict_shear hm h hu hz hr
  have hb := strict_bias hm h hu hz hr
  simp only [col,map_add,map_neg,map_smul,smul_eq_mul] at he hs hb ⊢
  rw [he,neg_zero,zero_add]
  exact mul_pos (powers h hi hg) (add_pos_of_pos_of_nonneg hs (mul_nonneg hi hb.le))

theorem win_neutral {a : Base → Plane} {x : ℝ} (h : Mark p) (hs : AnalyticAt ℝ a (base p))
    (hc : Cross p (a (base p)) x) (hr : col (gapD p a) rad (x,base p)=0)
    {i : ℝ} (hi : 0 ≤ i) (hg : 0<grade p) : 0<col (gapD p a) (0,wind p i) (x,base p) := by
  have h₀ : gapD p a (loc p x)=0 := sub_eq_zero.mpr hc.fix
  obtain ⟨w⟩ := raw hs hc.pos hc.zero hc.ray h₀
  obtain ⟨m,hm⟩ := w.regular h.range
  exact win_pressure hm h rfl h₀ hr hi hg

theorem speed_neg (p : Params) (v : ℝ) (d : Base) : speed p v (-d)= -speed p v d := by simp [speed];ring

theorem choose_up {b : Bool} {v : ℝ} (h : Mark p) (c : Crash p v) (hg : 0<grade p) :
    ∃ i∈Ico (0:ℝ) 1, signed b (speed p v (wind p i)) := by
  cases b
  · refine ⟨0,⟨le_rfl,zero_lt_one⟩,?_⟩
    rw [gust h c le_rfl]
    exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos c.low) (powers h le_rfl hg)) (sub_neg.mpr c.low)
  obtain ⟨i,hi,hv⟩ := exists_between c.high
  have ht := (c.low.trans hi).le
  refine ⟨i,⟨ht,hv⟩,?_⟩
  rw [gust h c ht]
  exact mul_pos (mul_pos (sq_pos_of_pos c.low) (powers h ht hg)) (sub_pos.mpr hi)

theorem choose_down {b : Bool} {v : ℝ} (h : Mark p) (c : Crash p v) (hg : 0<grade p) :
    ∃ i : ℝ, 0 ≤ i ∧ (b=false → 1 < i) ∧ signed b (speed p v (-wind p i)) := by
  cases b
  · refine ⟨2,by norm_num,by norm_num,?_⟩
    rw [speed_neg,gust h c (by norm_num)]
    exact neg_neg_of_pos (mul_pos (mul_pos (sq_pos_of_pos c.low) (powers h (by norm_num) hg))
      (sub_pos.mpr (c.high.trans (by norm_num))))
  refine ⟨0,le_rfl,by simp,?_⟩
  rw [speed_neg,gust h c le_rfl]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos c.low) (powers h le_rfl hg)) (sub_neg.mpr c.low))

end Chambers.Ascend.Basin.Vale

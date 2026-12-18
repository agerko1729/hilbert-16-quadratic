import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Signed crossings of the real line by a function with a finite
list of simple real zeros. We use one-sided conventions at the
zeros so that the signed sum minus the endpoint indicator is
locally constant even at a crossing. -/

open Filter Set
open scoped Topology
namespace Chambers.Crossing
noncomputable section

def on (s : ℝ) : ℤ := if 0 < s then 1 else 0
def sign (s : ℝ) : ℤ := if 0 < s then 1 else -1
def jump (a d x : ℝ) : ℤ :=
  if 0 < d then (if a < x then 1 else 0) else if a ≤ x then -1 else 0

theorem before {a d x : ℝ} (h : x < a) : jump a d x = 0 := by
  simp [jump, not_lt.mpr h.le, not_le.mpr h]

theorem after {a d x : ℝ} (h : a < x) : jump a d x = sign d := by
  simp [jump,sign,h,h.le]

private theorem off_jump {a d x : ℝ} (h : a ≠ x) :
    ∀ᶠ t in 𝓝 x, jump a d t = jump a d x := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [eventually_gt_nhds h] with t ht
    rw [after ht,after h]
  · filter_upwards [eventually_lt_nhds h] with t ht
    rw [before ht,before h]

private theorem off_zero {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ} (h : g x ≠ 0) :
    ∀ᶠ t in 𝓝 x, on (g t) = on (g x) := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [hg.continuousAt.eventually_lt continuousAt_const h] with t ht
    simp [on,h.not_gt,ht.not_gt]
  · filter_upwards [continuousAt_const.eventually_lt hg.continuousAt h] with t ht
    simp [on,h,ht]

private theorem at_zero {g w : ℝ → ℝ} {a : ℝ} (hw : Continuous w) (hd : w a ≠ 0)
    (he : ∀ t, g t = (t-a)*w t) :
    ∀ᶠ t in 𝓝 a, jump a (w a) t - on (g t) = jump a (w a) a - on (g a) := by
  rcases lt_or_gt_of_ne hd with h|h
  · filter_upwards [hw.continuousAt.eventually_lt continuousAt_const h] with t ht
    rw [he t,he a]
    by_cases hp : a ≤ t
    · have hq := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) ht.le
      simp [jump,on,h.not_gt,hp,hq.not_gt]
    · have hq := mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_not_ge hp)) ht
      simp [jump,on,h.not_gt,hp,hq]
  · filter_upwards [continuousAt_const.eventually_lt hw.continuousAt h] with t ht
    rw [he t,he a]
    by_cases hp : a < t
    · have hq := mul_pos (sub_pos.mpr hp) ht
      simp [jump,on,h,hp,hq]
    · have hq := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hp)) ht.le
      simp [jump,on,h,hp,hq.not_gt]

variable {α : Type*} {g : ℝ → ℝ} {s : Finset α} {a d : α → ℝ}

def jumps (s : Finset α) (a d : α → ℝ) (x : ℝ) : ℤ :=
  ∑ p ∈ s, jump (a p) (d p) x

private theorem away {x : ℝ} (h : ∀ p ∈ s, a p ≠ x) :
    ∀ᶠ t in 𝓝 x, jumps s a d t = jumps s a d x := by
  have ht : ∀ᶠ t in 𝓝 x, ∀ p ∈ s, jump (a p) (d p) t = jump (a p) (d p) x :=
    (eventually_all_finset s).mpr fun p hp => off_jump (h p hp)
  exact ht.mono fun _ h => Finset.sum_congr rfl h

theorem crossings
    (hg : Continuous g)
    (hz : ∀ x, g x = 0 → ∃ p ∈ s, a p = x)
    (hi : Set.InjOn a (s : Set α))
    (hp : ∀ p ∈ s, d p ≠ 0 ∧ ∃ w : ℝ → ℝ,
      Continuous w ∧ d p = w (a p) ∧ ∀ t, g t = (t - a p) * w t)
    (x y : ℝ) :
    jumps s a d y - jumps s a d x = on (g y) - on (g x) := by
  classical
  have hc : IsLocallyConstant (fun t => jumps s a d t - on (g t)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    by_cases h : ∃ p ∈ s, a p = t
    · obtain ⟨p,hps,rfl⟩ := h
      obtain ⟨hd,w,hw,hwd,he⟩ := hp p hps
      have hother : ∀ q ∈ s.erase p, a q ≠ a p := by
        intro q hq ht
        obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hq
        exact hn (hi hm hps ht)
      have hs (t : ℝ) : jumps s a d t = jumps (s.erase p) a d t + jump (a p) (d p) t :=
        (Finset.sum_erase_add _ _ hps).symm
      filter_upwards [away (d:=d) hother, at_zero hw (hwd ▸ hd) he] with t he₁ he₂
      rw [hs t,hs (a p),he₁,hwd]
      linarith only [he₂]
    · have h' : ∀ p ∈ s, a p ≠ t := fun p hp he => h ⟨p,hp,he⟩
      filter_upwards [away (d:=d) h',off_zero hg (fun H => h (hz t H))] with t he₁ he₂
      rw [he₁,he₂]
  have he := hc.apply_eq_of_preconnectedSpace x y
  linarith only [he]

end
end Chambers.Crossing

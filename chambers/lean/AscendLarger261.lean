/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendPositiveSink261
import AscendDrive261

/-!
Physical tests in the larger saddle chart, without any prescribed
factorization of the corrected polynomial.
-/
noncomputable section
namespace ChamberInputs
open Set FourCycles FourCycles.Oblique

variable {p : Params} {m : Plane} {G : Orbit} {P : ℝ → ℝ} {r : ℝ}

/-- A match with nonnegative secondary residue in the larger chart
admits an opposite-root profile. -/
theorem larger_represents (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (ht : p.θ < 0) (hb : 0 ≤ p.β) (h : Saddle.matched p) :
    ∃ a : Positive.Profile, Positive.Represents p a := by
  obtain ⟨σ,ρ,hr,hρ,_,he⟩ := corrected_pair hA hq hk ht.ne h
  have hs : σ ≤ -1 := by
    by_contra! hσ
    have hx := he (-1)
    unfold Positive.correction at hx
    have hv := mul_nonpos_of_nonneg_of_nonpos hb (show -1-p.A ≤ 0 by linarith)
    have hu := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (neg_pos.mpr ht) (sub_neg.mpr hσ))
      (show -1-ρ < 0 by linarith)
    linarith only [hx,hv,hu]
  exact Positive.represents_of_roots p hq (sub_pos.mp hk) hA ht.le
    (fun h => (ht.ne h).elim) hρ (show 0 < -σ by linarith)
    (by rw [he,sub_self,mul_zero]) (by rw [neg_neg,he,sub_self,mul_zero,zero_mul])

/-- A single occupied upper strong sink, for the nonnegative residue
alternative. The profile and neutral curvature need no angular test. -/
theorem larger_sink_curvature (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (ht : p.θ < 0) (hb : 0 ≤ p.β) (hy : 0 < m.2) (hs : p.field.trace m < 0)
    (hm : m ∈ p.field.marks) :
    (∃ b : Positive.Profile, Positive.Represents p b ∧ b.d < 0) ∧ One.Stable.Neutral p := by
  have hp := p.saddleRange_of_positive hA hq (sub_pos.mp hk)
  have ha : 0 < p.α := by
    rcases Params.sign_of_upper_mark hp hy hm with ⟨_,ha⟩|⟨he,_⟩|⟨he,_⟩
    · exact ha
    · exact (hs.ne he).elim
    exact (hs.not_gt he).elim
  obtain ⟨b,hb⟩ := larger_represents hA hq hk ht hb ((Saddle.regular_nest hp hy).matched hm)
  have hd : b.d < 0 := by
    have hv := mul_pos (show 0 < 1+p.A by linarith) ha
    rw [hb.shift_eq] at hv
    exact neg_of_mul_pos_right (pos_of_mul_pos_left hv (add_pos hA b.S_pos).le) (neg_neg_of_pos b.u_pos).le
  exact ⟨⟨b,hb,hd⟩,One.Stable.opposite_neutral hb hd⟩

/-- A bound of two distinct periodic orbits in any upper strong sink
nest of a larger saddle chart with three directions. -/
theorem larger_count (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (hd : 0 < disc p) (ht : p.θ < 0) (hy : 0 < m.2) (hs : p.field.trace m < 0) :
    ¬ 3 ≤ (p.field.nest m).encard := by
  rcases lt_or_ge p.β 0 with hb|hb
  · exact larger_sink_count hA hq hk hd ht hb hy hs
  by_cases hm : m ∈ p.field.marks
  swap
  · have he : p.field.nest m = ∅ := not_nonempty_iff_eq_empty.mp hm
    simp [he]
  obtain ⟨⟨b,h,ht⟩,_⟩ := larger_sink_curvature hA hq hk ht hb hy hs hm
  exact DriveTest.sink_count h ht hy

end ChamberInputs

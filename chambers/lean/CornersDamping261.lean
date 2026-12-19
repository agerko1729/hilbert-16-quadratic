/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendPositiveSink261
open Set FourCycles FourCycles.Oblique
open FourCycles.Perko.Chart
noncomputable section
namespace ChamberCorners
theorem strict_damping {c : Perko.Chart} {a : Plane}
    (h : a ∈ c.field.marks) (hy : 0 < a.2) (hb : 0 < c.B) :
    0 < c.d^2+4*c.B*(1+2*c.q)*c.g := by
  obtain ⟨r,_,he⟩ := mark_root h
  have heq : c.d^2+4*c.B*(1+2*c.q)*c.g = (2*c.B*r+c.d)^2 := by
    linear_combination -4*c.B*he
  refine lt_of_le_of_ne (heq.symm ▸ sq_nonneg _) ?_
  intro hzero
  obtain ⟨Γ, ⟨⟨z, hz, hm, ⟨T, hT, hp⟩, rfl⟩, _⟩, _, hs⟩ := h
  let L : Loop c.field := ⟨z, hz, hm, T, hT, hp⟩
  have hpos : ∀ s, 0 < y L s := by
    rcases half_plane L with h₁|h₂
    · exact h₁
    have hq := frame.surrounds_level (L:=L) hs
    simp only [height] at hq
    obtain ⟨s,hs⟩ := hq.2
    exact ((hy.trans hs).not_gt (h₂ s)).elim
  have hid (s : ℝ) : 4*c.B*y L s*c.damping (y L s) = (2*c.B*y L s+c.d)^2 := by
    unfold damping
    have hn := (hpos s).ne'
    field_simp
    nlinarith only [hzero]
  obtain ⟨E,hpe,hE⟩ := periodic_energy L
  have hd (s : ℝ) : 0 ≤ c.damping (y L s) := by
    have hh : 0 < 4*c.B*y L s := mul_pos (by positivity) (hpos s)
    exact nonneg_of_mul_nonneg_right ((hid s).symm ▸ sq_nonneg _) hh
  have hmono : Monotone E := monotone_of_deriv_nonneg
    (fun s => (hE s).differentiableAt)
    (fun s => (hE s).deriv.symm ▸ mul_nonneg (hd s) (sq_nonneg _))
  have ec (s t : ℝ) : E s = E t := by
    obtain ⟨v,hv,he⟩ := hpe.exists_mem_Ioc L.pos s t
    rw [he]
    exact le_antisymm ((hmono hv.2).trans_eq (hpe t)) (hmono hv.1.le)
  let f : ℝ → ℝ := fun s => (2*c.B*y L s+c.d)^2
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have he0 : deriv E s = 0 := (show IsLocalMin E s from
      Filter.Eventually.of_forall fun t => (ec s t).le).deriv_eq_zero
    rw [(hE s).deriv,mul_eq_zero,sq_eq_zero_iff] at he0
    refine ((((y_velocity L s).const_mul (2*c.B)).add_const c.d).pow 2).congr_deriv ?_
    rcases he0 with he|he
    · have he' := hid s
      rw [he,mul_zero] at he'
      have hx := sq_eq_zero_iff.mp he'.symm
      simp [hx]
    · have hv := (mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)
      simp [hv]
  obtain ⟨t,ht⟩ := damping_zero L
  have hc (s : ℝ) : 2*c.B*y L s+c.d = 0 := by
    have hv := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
      (fun t => (hf t).deriv) s t
    have he' := hid t
    rw [ht,mul_zero] at he'
    exact sq_eq_zero_iff.mp (hv.trans he'.symm)
  apply frame.nonconstant L (y L 0)
  intro s
  rw [height]
  apply mul_left_cancel₀ hb.ne'
  linarith only [hc s,hc 0]


theorem all_roots {c:Perko.Chart} {a:Plane} (h:a∈c.field.marks) (hy:0<a.2)
    (hn:c.B*(1+2*c.q)*c.g≠0):Nonempty c.Roots ∨ Nonempty c.BothRoots:=by
  rw [mul_assoc] at hn
  have hb:=left_ne_zero_of_mul hn
  apply classify_roots h hy hb (right_ne_zero_of_mul hn)
  rcases lt_or_gt_of_ne hb with hh|hh
  · exact (ChamberInputs.strict_damping h hy hh).ne'
  exact (strict_damping h hy hh).ne'
end ChamberCorners
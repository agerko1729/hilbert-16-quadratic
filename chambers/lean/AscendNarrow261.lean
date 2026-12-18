/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.CorrectedRoots

/-! Localized version of the strictly increasing smooth-factor
comparison in FourCycles.CorrectedRoots. Only the right ordinates
at common heights must obey the index bound. -/
open Set FourCycles FourCycles.Excursion
noncomputable section
namespace FourCycles.Positive
namespace Profile
variable (p : Profile)

theorem narrow_mono {l n : ℝ} (hl : 0<l) (hln : l<n) (hn : n≤p.k/p.q) :
    p.smooth l < p.smooth n := by
  apply rises hln (fun x hx => (p.smoothD (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
  intro x hx
  have hpos := hl.trans hx.1
  have hk := p.k_pos
  have hS := p.S_pos
  have hh : 0≤p.k-p.q*x := by linarith only [(le_div_iff₀ p.q_pos).mp (hx.2.le.trans hn)]
  rw [(p.smoothD hpos).deriv,
    show p.k*(x+p.S)*(1+x)-x*(p.S-1) = p.k*x*(1+x)+x+p.S*(p.k-p.q*x) by
      unfold k; ring]
  positivity

theorem narrow_separated (_hs : p.A ≤ p.k/p.q)
    {x y : ℝ} (hx : 0 < x) (hl : x < p.A) (hr : p.A < y) (hb : y≤p.k/p.q) (hd : p.d ≤ 0) :
    p.H x < p.H y := by
  have hy := p.A_pos.trans hr
  have ql : p.Q x ≤ 1 := by
    apply (div_le_iff_of_neg (sub_neg.mpr hl)).mpr
    unfold d at hd
    linarith
  have qr : 1 ≤ p.Q y := by
    apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
    unfold d at hd
    linarith
  rw [p.smooth_H, p.smooth_H]
  linarith only [mul_le_mul_of_nonneg_left ql (p.smooth_pos hx).le, p.narrow_mono hx (hl.trans hr) hb,
    mul_le_mul_of_nonneg_left qr (p.smooth_pos hy).le]

theorem narrow_left (hs : p.A ≤ p.k/p.q) (hd : 0 < p.d)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < p.A) : p.H x < p.H y := by
  have hx' := hxy.trans hy
  rw [p.smooth_H,p.smooth_H]
  exact (mul_lt_mul_of_pos_right (p.narrow_mono hx hxy (hy.le.trans hs))
    (zero_lt_one.trans (p.Q_left_gt hx' hd))).trans
    (mul_lt_mul_of_pos_left (p.Q_left_inc hxy hy hd) (p.smooth_pos (hx.trans hxy)))

theorem narrow_right (_hs : p.A ≤ p.k/p.q) (hd : 0 < p.d)
    {x y : ℝ} (hx : p.ρ < x) (hxy : x < y) (hb : y≤p.k/p.q) : p.H x < p.H y := by
  have hx' := p.ρ_pos.trans hx
  have hAx : p.A < x := (sub_pos.mp hd).trans hx
  have hQ : 0 < p.Q x := div_pos (sub_pos.mpr hx) (sub_pos.mpr hAx)
  have hu : p.Q x < p.Q y := by
    rw [p.Q_right hAx,p.Q_right (hAx.trans hxy)]
    linarith only [div_lt_div_of_pos_left hd (sub_pos.mpr hAx) (sub_lt_sub_right hxy p.A)]
  rw [p.smooth_H,p.smooth_H]
  exact (mul_lt_mul_of_pos_right (p.narrow_mono hx' hxy hb) hQ).trans
    (mul_lt_mul_of_pos_left hu (p.smooth_pos (hx'.trans hxy)))

end Profile

namespace Wings
variable {p : Profile} {W V : ℝ → ℝ} {v : Flight W} {w : Flight V} (a : Wings p v w)

variable (ht : ∀ x∈Ioc 0 (min v.h w.h), a.r x≤p.k/p.q)
include a ht
theorem narrow_shift (hm : v.Match w) (hs : p.A ≤ p.k/p.q) : 0 < p.d := by
  by_contra! hd
  obtain ⟨c,hc,he⟩ := hm.equal_force
  have hl := a.left c ⟨hc.1, hc.2.le.trans (min_le_left _ _)⟩
  have hr := a.right c ⟨hc.1, hc.2.le.trans (min_le_right _ _)⟩
  exact (p.narrow_separated hs hl.1 hl.2 hr (ht _ ⟨hc.1,hc.2.le⟩) hd).ne (a.equal_H ⟨hc.1,hc.2.le⟩ he)

theorem narrow_switch (hs : p.A ≤ p.k/p.q) (hd : 0 < p.d)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ min v.h w.h)
    (he : W x ≤ V x) : W y < V y := by
  have hl : x ∈ Ioc 0 (min v.h w.h) := ⟨hx,hxy.le.trans hy⟩
  have hr : y ∈ Ioc 0 (min v.h w.h) := ⟨hx.trans hxy,hy⟩
  have hv := hy.trans (min_le_left _ _)
  have hw := hy.trans (min_le_right _ _)
  have hn := p.narrow_right hs hd (a.beyond_root hl hd he) (a.r_inc hx hxy hw) (ht _ hr)
  have hi := p.narrow_left hs hd (a.left y ⟨hr.1,hv⟩).1 (a.l_dec hx hxy hv)
    (a.left x ⟨hx,hxy.le.trans hv⟩).2
  linarith only [a.difference hl, a.difference hr,he,mul_lt_mul_of_pos_left hn p.u_pos,
    mul_lt_mul_of_pos_left hi p.u_pos]

theorem narrow_duration (hm : v.Match w) (hs : p.A ≤ p.k/p.q) :
    w.duration < v.duration := by
  have hd := a.narrow_shift ht hm hs
  obtain ⟨c, hc, he⟩ := hm.equal_force
  let sw : v.Switch w := ⟨c, hc.1, hc.2.trans_le (min_le_left _ _),
    hc.2.trans_le (min_le_right _ _), fun x hx => lt_of_not_ge (fun ho =>
      he.not_lt (a.narrow_switch ht hs hd hx.1 hx.2 hc.2.le ho)),
    fun x hx => a.narrow_switch ht hs hd hc.1 hx.1 hx.2 he.le⟩
  obtain ⟨X⟩ := v.has_motion
  obtain ⟨Y⟩ := w.has_motion
  apply sw.secant hm X Y
  intro x y h₁ h₂ h₃
  have hx := hc.1.trans h₁
  have hl : x ∈ Ioc 0 v.h := ⟨hx, h₂.le.trans h₃⟩
  have hr : y ∈ Ioc 0 v.h := ⟨hx.trans h₂, h₃⟩
  have h := p.narrow_left hs hd (a.left y hr).1 (a.l_dec hx h₂ h₃) (a.left x hl).2
  rw [a.Lforce y hr, a.Lforce x hl, Profile.W, Profile.W, a.left_F hl, a.left_F hr]
  linarith only [mul_lt_mul_of_pos_left h p.u_pos,
    mul_lt_mul_of_pos_right (gamma_bounds p.q_pos).2 (sub_pos.mpr h₂)]

end Wings
end FourCycles.Positive

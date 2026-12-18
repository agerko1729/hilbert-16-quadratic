/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendDuetWide261

/-! Raising the linear coefficient with the constant coefficient fixed.
    We adapt the force and station arguments of FourCycles/StablePath,
    StableProjection and StableStation to this variation. The secondary
    amplitude may decrease, but stays above the scale ratio. -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One.Stable
open Saddle
variable {p : Params} {b : Positive.Profile} {g : Drive} {x t : ℝ}

structure ShortPitch (p : Params) (g : Drive) : Prop where
  old : StraightRise p (Chambers.Fence.Port.lift p)
  S : ∀ y > 0, 0 < g.eval y
  quad : g.quad=0
  scale : 0<scaleRatio p
  floor : ∀t∈Icc (0:ℝ) 1,scaleRatio p≤(g.shift p t).β
  joined : (g.shift p 1).α=0

namespace ShortPitch
variable (w : ShortPitch p g)
include w

theorem H : p.saddleRange := w.old.H
theorem q : 0<p.q := w.old.q
theorem k : 0<p.k := w.old.k
theorem pole : 0<p.α := w.old.pole
theorem gamma : p.γ∈Ioo 0 (1/4) := w.old.gamma
theorem beta (ht : t ∈ Icc 0 1) : 0<(g.shift p t).β := w.scale.trans_le (w.floor t ht)
theorem theta_le (_ht : t ∈ Icc 0 1) : (g.shift p t).θ ≤ 0 := by
  rw [Drive.shifted_θ,w.quad,mul_zero,add_zero]
  exact w.old.scale.le

theorem range (t : ℝ) : (g.shift p t).saddleRange := w.H
theorem alpha_eq (t : ℝ) : (g.shift p t).α = (1-t)*p.α := by
  have h := w.joined
  rw [Drive.shifted_α,one_mul,sub_eq_zero] at h
  rw [Drive.shifted_α,mul_div_assoc,←h];ring
theorem alpha (ht : t < 1) : 0 < (g.shift p t).α := by
  rw [w.alpha_eq];exact mul_pos (sub_pos.mpr ht) w.pole
theorem correction (t y : ℝ) :
    Positive.correction (g.shift p t) y = Positive.correction p y-t*g.eval y := by
  have := w.H.1
  simp only [Positive.correction,Drive.shifted_A,Drive.shifted_α,Drive.shifted_β,Drive.shifted_θ]
  unfold Drive.eval;field_simp;ring

theorem shifted_force (hx : 0 < x) (ha : x ≠ p.A) :
    W (g.shift p t) x = Power.Ω (g.shift p t) x+(g.shift p t).α*Saddle.pole p x :=
  force_regular (g.shift p t) w.H.1 w.k.ne' w.q.ne' (by simp;linarith [w.q]) w.H.2.2.2 hx ha

theorem positive_of_F (hx : 0 < x) (ht : t ∈ Icc 0 1) (he : F p x ≤ 0) :
    0 < Power.Ω (g.shift p t) x := by
  have h₁ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr w.gamma.1.le) he
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (w.theta_le ht) (S_pos p hx).le
  have hj : 0 < Saddle.J p x := div_pos (S_pos p hx) (by positivity)
  have h₃ := mul_pos (w.beta ht) hj
  change 0 < -p.γ*F p x-(g.shift p t).θ*Saddle.S p x+(g.shift p t).β*Saddle.J p x
  linarith only [h₁,h₂,h₃]

theorem early_gap (ht : t ∈ Icc 0 1) {y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ index p) :
    Power.Ω (g.shift p t) x-p.γ*height p x < Power.Ω (g.shift p t) y-p.γ*height p y := by
  have h₁ : Saddle.S p x < Saddle.S p y := Real.rpow_lt_rpow hx.le hxy w.k
  have h₂ := J_early w.q ⟨hx,(hxy.trans_le hy).le⟩ ⟨hx.trans hxy,hy⟩ hxy
  change -p.γ*F p x-(g.shift p t).θ*Saddle.S p x+(g.shift p t).β*Saddle.J p x-p.γ*height p x <
    -p.γ*F p y-(g.shift p t).θ*Saddle.S p y+(g.shift p t).β*Saddle.J p y-p.γ*height p y
  rw [height_eq p (by linarith [w.q])]
  linarith only [mul_le_mul_of_nonpos_left h₁.le (w.theta_le ht),
    mul_lt_mul_of_pos_left h₂ (w.beta ht)]

theorem left_ge (ht : 0 ≤ t) (hx : x ∈ Ioo 0 p.A) : W p x ≤ W (g.shift p t) x := by
  rcases ht.eq_or_lt with rfl|h
  · rw [Drive.zero]
  exact (g.left_strict h w.S hx).le

theorem section_shift (s : Flights p) (ht : t∈Icc 0 1) : 0 < Power.Ω (g.shift p t) p.A := by
  rcases le_total (index p) p.A with h|h
  · exact w.positive_of_F w.H.1 ht (beyond_index w.H.1 w.q w.k h).le
  obtain ⟨r,hr,hδ⟩ := s.i.affine_tail ⟨le_rfl,s.i.h_pos⟩
  obtain ⟨hx,hxA,he⟩ := s.left r (Ioo_subset_Ioc_self hr)
  have huv := w.left_ge ht.1 ⟨hx,hxA⟩
  have hh := w.early_gap ht hx hxA h
  rw [height_zero,he] at hh
  rw [w.shifted_force hx hxA.ne] at huv
  have hp : 0≤(g.shift p t).α := by rw [w.alpha_eq];exact mul_nonneg (sub_nonneg.mpr ht.2) w.pole.le
  have hn : (g.shift p t).α*Saddle.pole p (s.l r)≤0 := mul_nonpos_of_nonneg_of_nonpos hp
    (div_neg_of_pos_of_neg (S_pos p hx) (sub_neg.mpr hxA)).le
  change (r-0)/4≤W p (s.l r) at hδ
  linarith only [hh,huv,hn,hδ,mul_lt_mul_of_pos_right w.gamma.2 hr.1]

theorem right_positive (ht : t ∈ Icc 0 1) (s : Flights p) (hx : p.A < x) :
    0 < W (g.shift p t) x := by
  have h₀ := w.H.1.trans hx
  rw [w.shifted_force h₀ hx.ne']
  have ha : 0 ≤ (g.shift p t).α := by rw [w.alpha_eq];exact mul_nonneg (sub_nonneg.mpr ht.2) w.pole.le
  refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg ha (div_pos (S_pos p h₀) (sub_pos.mpr hx)).le)
  rcases le_total (index p) x with hi|hi
  · exact w.positive_of_F h₀ ht (beyond_index w.H.1 w.q w.k hi).le
  have hh := w.early_gap ht w.H.1 hx hi
  rw [height_zero] at hh
  linarith only [hh,w.section_shift s ht,mul_pos w.gamma.1 (height_pos p w.H h₀ hx.ne')]

theorem earlier (h : Positive.Represents p b) (s : Flights p) (ht : 0 ≤ t)
    (hx : x ∈ Ioo 0 p.A) (he : W (g.shift p t) x ≤ 0) :
    ∃ y ∈ Ioo 0 x, p.γ*(height p y-height p x) < W (g.shift p t) y := by
  obtain ⟨l,hl,hh,hL⟩ := w.old.left_margin h s
  have hlt : l < x := lt_of_not_ge (fun hle => (hL x ⟨hx.1,hle⟩).not_ge ((w.left_ge ht hx).trans he))
  have h₀ := height_pos p w.H hx.1 hx.2.ne
  have h₁ := (height_anti p w.H (Ioo_subset_Ioc_self hl) (Ioo_subset_Ioc_self hx) hlt).trans hh
  obtain ⟨u,hu,hδ⟩ := s.i.affine_tail ⟨h₀.le,h₁⟩
  obtain ⟨h₂,h₃,h₄⟩ := s.left u ⟨h₀.trans hu.1,hu.2.le⟩
  have hv := ((height_anti p w.H).lt_iff_gt (Ioo_subset_Ioc_self hx) ⟨h₂,h₃.le⟩).mp (hu.1.trans_eq h₄.symm)
  refine ⟨s.l u,⟨h₂,hv⟩,?_⟩
  rw [h₄]
  change (u-height p x)/4 ≤ W p (s.l u) at hδ
  linarith only [hδ,mul_lt_mul_of_pos_right w.gamma.2 (sub_pos.mpr hu.1),w.left_ge ht ⟨h₂,h₃⟩]

theorem joined_positive (h : Positive.Represents p b) (s : Flights p) (hx : x ∈ Ioo 0 p.A) :
    0 < W (g.shift p 1) x := by
  by_contra! he
  have hT : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hg {y : ℝ} (hy : y ∈ Ioo 0 p.A) : W (g.shift p 1) y = Power.Ω (g.shift p 1) y := by
    rw [w.shifted_force hy.1 hy.2.ne,w.joined,zero_mul,add_zero]
  rcases le_total (index p) x with hi|hi
  · rw [hg hx] at he
    exact he.not_gt (w.positive_of_F hx.1 hT (beyond_index w.H.1 w.q w.k hi).le)
  obtain ⟨y,hy,hh⟩ := w.earlier h s hT.1 hx he
  rw [hg ⟨hy.1,hy.2.trans hx.2⟩] at hh
  rw [hg hx] at he
  linarith only [w.early_gap hT hy.1 hy.2 hi,he,hh]

end ShortPitch
end FourCycles.One.Stable

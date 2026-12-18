/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.StableStation

/-! The restoring estimates for a straight horizontal drive.
Adapted from FourCycles/StablePath, StableProjection and
StableStation at the pinned revision of agerko1729.
Here the quadratic coefficient remains fixed for every q.
No assertion of terminal orbit absence is used. -/


namespace FourCycles.One.Stable
open Set
noncomputable section
set_option maxHeartbeats 1100000

structure StraightRise (p : Params) (g : Drive) : Prop where
  H : p.saddleRange
  q : 0 < p.q
  k : 0 < p.k
  S : ∀ y > 0, 0 < g.eval y
  quad : g.quad = 0
  corner : Positive.correction p 0 < 0
  const : 0 < g.const
  scale : p.θ < 0
  pole : 0 < p.α
  amplitude : 0 < p.β
  inc : g.quad*(1+p.A)^2 ≤ g.eval (-1)
  joined : (g.shift p 1).α = 0

variable {p : Params} {v : Positive.Profile} {g : Drive}

namespace StraightRise
variable (w : StraightRise p g) {t : ℝ}
include w

theorem range (t : ℝ) : (g.shift p t).saddleRange := w.H
theorem quad_ge : 0 ≤ g.quad := by rw [w.quad]
theorem quad_le : g.quad ≤ -p.θ := by rw [w.quad];linarith [w.scale]
theorem theta (ht : t ∈ Ico 0 1) : (g.shift p t).θ < 0 := by
  rw [Drive.shifted_θ]
  linarith only [mul_le_mul_of_nonneg_left w.quad_le ht.1,mul_lt_mul_of_pos_right ht.2 (neg_pos.mpr w.scale)]
theorem alpha_eq (t : ℝ) : (g.shift p t).α = (1-t)*p.α := by
  have h := w.joined
  rw [Drive.shifted_α,one_mul,sub_eq_zero] at h
  rw [Drive.shifted_α,mul_div_assoc,←h];ring
theorem beta (ht : 0 ≤ t) : p.β ≤ (g.shift p t).β := by
  have hA := w.H.1
  have hh := (mul_nonneg w.quad_ge (sq_nonneg (1+p.A))).trans w.inc
  rw [Drive.shifted_β];exact le_add_of_nonneg_right (by positivity)
theorem theta_le (ht : t ∈ Icc 0 1) : (g.shift p t).θ ≤ 0 := by
  rw [Drive.shifted_θ]
  linarith only [mul_le_mul_of_nonneg_right ht.2 w.quad_ge,w.quad_le]
theorem alpha (ht : t < 1) : 0 < (g.shift p t).α := by
  rw [w.alpha_eq];exact mul_pos (sub_pos.mpr ht) w.pole
theorem correction (t y : ℝ) :
    Positive.correction (g.shift p t) y = Positive.correction p y-t*g.eval y := by
  have := w.H.1
  simp only [Positive.correction,Drive.shifted_A,Drive.shifted_α,Drive.shifted_β,Drive.shifted_θ]
  unfold Drive.eval;field_simp;ring

theorem profile (ht : t ∈ Ico 0 1) : ∃ b, Positive.Represents (g.shift p t) b ∧ b.d < 0 := by
  have hp := w.range t
  have hv : Positive.correction (g.shift p t) 0 < 0 := by
    rw [w.correction]
    simp only [Drive.eval,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    exact (sub_le_self _ (mul_nonneg ht.1 w.const.le)).trans_lt w.corner
  obtain ⟨b,hb⟩ := represented hp.1 w.q w.k (w.theta ht) hv
  have hz := mul_pos (show 0 < 1+(g.shift p t).A by linarith [hp.1]) (w.alpha ht.2)
  rw [hb.shift_eq] at hz
  exact ⟨b,hb,neg_of_mul_pos_right (pos_of_mul_pos_left hz (add_pos hp.1 b.S_pos).le)
    (neg_nonpos.mpr b.u_pos.le)⟩

end StraightRise
end
end FourCycles.One.Stable


open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One.Stable
open Saddle
variable {p : Params} {b : Positive.Profile} {g : Drive} {x t : ℝ}

namespace StraightRise
variable (w : StraightRise p g)
include w

theorem gamma : p.γ ∈ Ioo 0 (1/4) := by rw [←Positive.gamma_eq];exact Positive.gamma_bounds w.q

theorem regular (hx : 0 < x) (ha : x ≠ p.A) :
    W p x = Power.Ω p x+p.α*Saddle.pole p x :=
  force_regular p w.H.1 w.k.ne' w.q.ne' (by linarith [w.q]) w.H.2.2.2 hx ha

theorem section_pos (s : Flights p) : 0 < Power.Ω p p.A := by
  have ha := w.H.1
  have hS := S_pos p ha
  have hJ : 0 < Saddle.J p p.A := div_pos hS (by positivity)
  rcases le_total (index p) p.A with h|h
  · have hF := beyond_index ha w.q w.k h
    unfold Power.Ω
    linarith only [mul_neg_of_pos_of_neg w.gamma.1 hF,mul_neg_of_neg_of_pos w.scale hS,
      mul_pos w.amplitude hJ]
  obtain ⟨t,ht,hδ⟩ := s.i.affine_tail ⟨le_rfl,s.i.h_pos⟩
  obtain ⟨hx,hxA,he⟩ := s.left t (Ioo_subset_Ioc_self ht)
  have hl := J_early w.q ⟨hx,(hxA.trans_le h).le⟩ ⟨ha,h⟩ hxA
  have hv : Saddle.S p (s.l t) < Saddle.S p p.A := Real.rpow_lt_rpow hx.le hxA w.k
  change (t-0)/4 ≤ W p (s.l t) at hδ
  rw [w.regular hx hxA.ne] at hδ
  rw [height_eq p (by linarith [w.q])] at he
  have hu := mul_neg_of_pos_of_neg w.pole (div_neg_of_pos_of_neg (S_pos p hx) (sub_neg.mpr hxA))
  change p.α*Saddle.pole p (s.l t) < 0 at hu
  unfold Power.Ω at hδ ⊢
  linarith only [hδ,hu,mul_lt_mul_of_neg_left hv w.scale,mul_lt_mul_of_pos_left hl w.amplitude,
    congrArg (fun z => p.γ*z) he,mul_lt_mul_of_pos_right w.gamma.2 ht.1]

theorem left_margin (h : Positive.Represents p b) (s : Flights p) :
    ∃ l ∈ Ioo 0 p.A, height p l < s.i.h ∧ ∀ x ∈ Ioc 0 l, 0 < W p x := by
  obtain ⟨t,ht,hh⟩ := s.common.not_ordered
  have ht₁ := ht.2.trans_le (min_le_left _ _)
  have ht₂ := ht.2.trans_le (min_le_right _ _)
  let l := s.l t
  let n := s.n t
  obtain ⟨hl,hlA,hlh⟩ := s.left _ ⟨ht.1,ht₂.le⟩
  obtain ⟨hn,hnh⟩ := s.right _ ⟨ht.1,ht₁.le⟩
  change 0 < l at hl
  change l < p.A at hlA
  change p.A < n at hn
  have hn' := w.H.1.trans hn
  have hv : F p l = F p n := by
    have he : height p l = height p n := hlh.trans hnh.symm
    rw [height_eq p (by linarith [w.q])] at he
    linarith only [he]
  change W p n ≤ W p l at hh
  have hsl := S_pos p hl
  have hsn := S_pos p hn'
  have he₁ : 0 < p.α*Saddle.pole p n := mul_pos w.pole (div_pos hsn (sub_pos.mpr hn))
  have he₂ : p.α*Saddle.pole p l < 0 := mul_neg_of_pos_of_neg w.pole
    (div_neg_of_pos_of_neg hsl (sub_neg.mpr hlA))
  have hnF : F p n < 0 := by
    apply beyond_index w.H.1 w.q w.k
    by_contra! hi
    have hj := J_early w.q ⟨hl,((hlA.trans hn).trans hi).le⟩ ⟨hn',hi.le⟩ (hlA.trans hn)
    have hS : Saddle.S p l < Saddle.S p n := Real.rpow_lt_rpow hl.le (hlA.trans hn) w.k
    rw [w.regular hl hlA.ne,w.regular hn' hn.ne',Power.Ω,Power.Ω,hv] at hh
    linarith only [hh,mul_lt_mul_of_neg_left hS w.scale,mul_lt_mul_of_pos_left hj w.amplitude,he₁,he₂]
  have hu : -p.γ*F p l < W p l := by
    have hj : 0 < Saddle.J p n := div_pos hsn (by positivity)
    rw [w.regular hn' hn.ne',Power.Ω] at hh
    rw [hv]
    linarith only [hh,mul_neg_of_neg_of_pos w.scale hsn,mul_pos w.amplitude hj,he₁]
  have hL : l < b.ρ := by
    rw [Positive.correction_force p w.q (sub_pos.mp w.k) w.H.1 hl hlA.ne,
      h.correction_eq,lt_add_iff_pos_right] at hu
    have hneg : (l-p.A)*(1+l) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hlA) (by positivity)
    have hp' := (div_pos_iff.mp hu).resolve_left (fun h => hneg.not_gt h.2) |>.1
    exact sub_neg.mp (neg_of_mul_neg_right
      (neg_of_mul_neg_left (neg_of_mul_neg_right hp' hsl.le) (add_pos hl b.S_pos).le) b.u_pos.le)
  refine ⟨l,⟨hl,hlA⟩,hlh.trans_lt ht₂,?_⟩
  intro x hx
  have hxa := hx.2.trans_lt hlA
  have ht' := (height_anti p w.H).antitoneOn ⟨hx.1,hxa.le⟩ ⟨hl,hlA.le⟩ hx.2
  rw [height_eq p (by linarith [w.q])] at ht'
  have hF : F p x < 0 := by linarith only [hv,hnF,ht']
  rw [Positive.correction_force p w.q (sub_pos.mp w.k) w.H.1 hx.1 hxa.ne,h.correction_eq]
  exact add_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos w.gamma.1) hF)
    (div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (S_pos p hx.1) (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg b.u_pos (sub_neg.mpr (hx.2.trans_lt hL))) (add_pos hx.1 b.S_pos)))
      (mul_neg_of_neg_of_pos (sub_neg.mpr hxa) (by linarith [hx.1])))

theorem section_shift (s : Flights p) (ht : 0 ≤ t) : 0 < Power.Ω (g.shift p t) p.A := by
  have ha := w.H.1
  have h : Power.Ω (g.shift p t) p.A = Power.Ω p p.A+
      t*Saddle.S p p.A*(g.eval (-1)/(1+p.A)^2-g.quad) := by
    unfold Power.Ω Saddle.J
    rw [Drive.shifted_θ,Drive.shifted_β]
    change -p.γ*F p p.A-(p.θ+t*g.quad)*Saddle.S p p.A+
      (p.β+t*g.eval (-1)/(1+p.A))*(Saddle.S p p.A/(1+p.A)) = _
    field_simp;ring
  have hv : g.quad ≤ g.eval (-1)/(1+p.A)^2 := (le_div_iff₀ (by positivity)).mpr w.inc
  rw [h]
  exact add_pos_of_pos_of_nonneg (w.section_pos s)
    (mul_nonneg (mul_nonneg ht (S_pos p ha).le) (sub_nonneg.mpr hv))

theorem shifted_force (hx : 0 < x) (ha : x ≠ p.A) :
    W (g.shift p t) x = Power.Ω (g.shift p t) x+(g.shift p t).α*Saddle.pole p x :=
  force_regular (g.shift p t) w.H.1 w.k.ne' w.q.ne' (by simp;linarith [w.q]) w.H.2.2.2 hx ha

theorem positive_of_F (hx : 0 < x) (ht : t ∈ Icc 0 1) (he : F p x ≤ 0) :
    0 < Power.Ω (g.shift p t) x := by
  have h₁ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr w.gamma.1.le) he
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (w.theta_le ht) (S_pos p hx).le
  have hj : 0 < Saddle.J p x := div_pos (S_pos p hx) (by positivity)
  have h₃ := mul_pos (w.amplitude.trans_le (w.beta ht.1)) hj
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
    mul_lt_mul_of_pos_left h₂ (w.amplitude.trans_le (w.beta ht.1))]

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
  linarith only [hh,w.section_shift s ht.1,mul_pos w.gamma.1 (height_pos p w.H h₀ hx.ne')]

theorem left_ge (ht : 0 ≤ t) (hx : x ∈ Ioo 0 p.A) : W p x ≤ W (g.shift p t) x := by
  rcases ht.eq_or_lt with rfl|h
  · rw [Drive.zero]
  exact (g.left_strict h w.S hx).le

theorem earlier (h : Positive.Represents p b) (s : Flights p) (ht : 0 ≤ t)
    (hx : x ∈ Ioo 0 p.A) (he : W (g.shift p t) x ≤ 0) :
    ∃ y ∈ Ioo 0 x, p.γ*(height p y-height p x) < W (g.shift p t) y := by
  obtain ⟨l,hl,hh,hL⟩ := w.left_margin h s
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

end StraightRise
end FourCycles.One.Stable
end


namespace FourCycles.One.Stable
open Set Filter Saddle
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile} {g : Drive} {x t : ℝ}

private theorem root_rate (hp : p.saddleRange) (hq : 0 < p.q)
    (hx : x ∈ Ioo 0 p.A) (he : p.R x = 0) (hs : 0 < Saddle.slope p x) :
    Confinement.slope p x < 0 := by
  have hv := S_deriv p hx.1
  have hd := Confinement.slope_deriv p hx.1.ne'
  have hu := hasDerivAt_id' x
  have hz : (x-p.A)*(1+x) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) (by linarith [hx.1])
  have hi := (hv.neg.mul hd).div ((hu.sub_const p.A).mul (hu.const_add 1)) hz.ne
  have hh := (W_deriv_all p hp (by linarith) hx.1 hx.2.ne).unique hi
  simp only [Pi.mul_apply,Pi.neg_apply,he,mul_zero,zero_add,zero_mul,sub_zero] at hh
  have hr := (mul_neg_of_pos_of_neg hs (heightD_left p hx.1 hx.2))
  rw [hh] at hr
  have h₁ := (div_neg_iff.mp hr).resolve_left (fun h => (sq_nonneg _).not_gt h.2) |>.1
  exact neg_of_mul_pos_right (pos_of_mul_neg_left h₁ hz.le) (neg_nonpos.mpr (S_pos p hx.1).le)

private theorem joined_rate (hp : p.saddleRange) (hq : 0 < p.q) (ha : p.α = 0)
    (he : p.R p.A = 0) (hs : 0 < Power.Ω p p.A) : Confinement.slope p p.A < 0 := by
  have hA := hp.1
  let u := fun x => -S p x*p.R x
  let v := fun x => Power.Ω p x*((x-p.A)*(1+x))
  have heq : u =ᶠ[𝓝 p.A] v := by
    filter_upwards [eventually_gt_nhds hA] with x hx
    rcases eq_or_ne x p.A with rfl|h
    · simp [u,v,he]
    have hw := Saddle.Measure.base_eq hp (by linarith) ha hx h
    exact (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h) (by positivity))).mp hw
  have hu := ((S_deriv p hA).neg.mul (Confinement.slope_deriv p hA.ne'))
  have hΩ : DifferentiableAt ℝ (Power.Ω p) p.A :=
    ((((F_deriv_regular p hp.2.1 hq.ne' (by positivity) hA).const_mul (-p.γ)).sub
      ((S_deriv p hA).const_mul p.θ)).add ((J_deriv p hA).const_mul p.β)).differentiableAt
  have hd := hasDerivAt_id' p.A
  have hv := hΩ.hasDerivAt.mul ((hd.sub_const p.A).mul (hd.const_add 1))
  have hh := hu.unique (hv.congr_of_eventuallyEq heq)
  simp only [Pi.mul_apply,Pi.neg_apply,he,sub_self,mul_zero,zero_mul,one_mul,zero_add,add_zero] at hh
  have hz : 0 < -S p p.A*Confinement.slope p p.A := by rw [hh];positivity
  exact neg_of_mul_pos_right hz (neg_nonpos.mpr (S_pos p hA).le)

namespace StraightRise
variable (w : StraightRise p g)
include w

theorem conditions (hp : Conditions p) (ht : t ∈ Ico 0 1) : Conditions (g.shift p t) := by
  have hb := w.beta ht.1
  refine ⟨hp.A,w.q,w.k,w.alpha ht.2,w.amplitude.trans_le hb,fun hz => ?_⟩
  obtain ⟨hl,hu⟩ := hp.large hz
  have ht' : p.θ ≤ (g.shift p t).θ := by
    rw [Drive.shifted_θ]
    exact le_add_of_nonneg_right (mul_nonneg ht.1 w.quad_ge)
  refine ⟨lt_of_le_of_lt ?_ hl,hu⟩
  have h₁ := mul_le_mul_of_nonpos_right hb
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (frac_lt hp.A).le) (sub_nonpos.mpr hu.le))
  rw [show frac p.A = p.p from rfl] at h₁
  unfold Q
  rw [Drive.shifted_p,Drive.shifted_k]
  linarith only [h₁,mul_le_mul_of_nonneg_left ht' w.k.le]

theorem internal_rate (h : Positive.Represents p b) (s : Flights p)
    (hp : Conditions p) (ht : t ∈ Ico 0 1) (hx : x ∈ Ioo 0 p.A)
    (he : (g.shift p t).R x = 0) : Confinement.slope (g.shift p t) x < 0 := by
  let v := g.shift p t
  have hz : W v x = 0 := by unfold W v;rw [he,mul_zero,zero_div]
  obtain ⟨y,hy,hg⟩ := w.earlier h s ht.1 hx hz.le
  have hm : p.γ < Saddle.slope v x := by
    by_contra! hn
    let f := fun z => W v z-p.γ*height v z
    have hd (z : ℝ) (hj : z ∈ Icc y x) : HasDerivAt f
        ((Saddle.slope v z-p.γ)*heightD v z) z := by
      have hpos := hy.1.trans_le hj.1
      have hne := (hj.2.trans_lt hx.2).ne
      convert! (W_deriv_all v (w.range t) (by change p.q ≠ -1;linarith [w.q]) hpos hne).sub
        ((height_derivative v (w.range t) hpos).const_mul p.γ) using 1
      ring
    have hf : f y < f x := Excursion.rises hy.2
      (fun _ hj => (hd _ hj).continuousAt.continuousWithinAt) (by
        intro z hj
        have hu : Saddle.slope v z < p.γ := lt_of_not_ge (fun he =>
          hn.not_gt (upward (w.conditions hp ht) (hy.1.trans hj.1) hj.2 hx.2 le_rfl he))
        rw [(hd _ (Ioo_subset_Icc_self hj)).deriv]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hu) (heightD_left v (hy.1.trans hj.1) (hj.2.trans hx.2)))
    unfold f at hf
    rw [hz] at hf
    change W (g.shift p t) y-p.γ*height p y < 0-p.γ*height p x at hf
    linarith only [hf,hg]
  exact root_rate (w.range t) w.q hx he (w.gamma.1.trans hm)

theorem root_bounds (h : Positive.Represents p b) (s : Flights p) (hp : Conditions p)
    (ht : t ∈ Icc 0 1) (hx : 0 < x) (he : (g.shift p t).R x = 0) :
    x ≤ p.A ∧ Confinement.slope (g.shift p t) x < 0 := by
  have hzero : W (g.shift p t) x = 0 := by unfold W;rw [he,mul_zero,zero_div]
  have hx' : x ≤ p.A := le_of_not_gt fun hn => (w.right_positive ht s hn).ne' hzero
  refine ⟨hx',?_⟩
  rcases ht.2.eq_or_lt with rfl|hr
  · rcases hx'.eq_or_lt with rfl|hl
    · exact joined_rate (w.range 1) w.q w.joined he (w.section_shift s zero_le_one)
    exact ((w.joined_positive h s ⟨hx,hl⟩).ne' hzero).elim
  rcases hx'.eq_or_lt with rfl|hl
  · have ha := w.alpha hr
    rw [Params.α,Drive.shifted_A,he,neg_zero,zero_div] at ha
    exact ha.false.elim
  exact w.internal_rate h s hp ⟨ht.1,hr⟩ ⟨hx,hl⟩ he

theorem roots_equal (h : Positive.Represents p b) (s : Flights p) (hp : Conditions p)
    (ht : t ∈ Icc 0 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : (g.shift p t).R x = 0) (h₂ : (g.shift p t).R y = 0) : x = y := by
  let v := g.shift p t
  have key (u z : ℝ) (hu : 0 < u) (he : v.R u = 0) (hf : v.R z = 0) : ¬ u < z := by
    intro hlt
    have hd (y : ℝ) (hy : y ∈ Icc u z) := (Confinement.slope_deriv v (hu.trans_le hy.1).ne').neg
    have hh := Excursion.upcross (f := -v.R) hlt (fun y hy => (hd y hy).differentiableAt)
      (fun y hy he' => by
        rw [(hd y hy).deriv]
        exact neg_pos.mpr (w.root_bounds h s hp ht (hu.trans_le hy.1) (neg_eq_zero.mp he')).2)
      (by simp [he])
    simp [hf] at hh
  exact le_antisymm (le_of_not_gt (key y x hy h₂ h₁)) (le_of_not_gt (key x y hx h₁ h₂))

theorem mark_bounds (h : Positive.Represents p b) (s : Flights p) (hp : Conditions p)
    (ht : t ∈ Icc 0 1) {z : Plane} (hx : 0 ≤ z.2) (he : (g.shift p t).field.eval z = 0) :
    z.2 ∈ Ioc 0 p.A ∧ 0 < (g.shift p t).field.det z ∧ (g.shift p t).field.trace z ≤ 0 := by
  let v := g.shift p t
  have hg : 0 < v.A/(1+2*v.q) := div_pos w.H.1 (by change 0 < 1+2*p.q;linarith [w.q])
  have hz : 0 < z.2 := lt_of_le_of_ne hx (by
    intro hh
    have hu := congrArg Prod.snd he
    rw [Params.field_eval] at hu
    change z.1*z.2+v.A/(1+2*v.q) = 0 at hu
    rw [←hh,mul_zero,zero_add] at hu
    exact hg.ne' hu)
  have hform := Params.nullcline_of_mark hz he
  have hR : v.R z.2 = 0 := by rw [hform,Params.field_nullcline _ hz.ne'] at he;exact congrArg Prod.fst he
  obtain ⟨hr,hv⟩ := w.root_bounds h s hp ht hz hR
  refine ⟨⟨hz,hr⟩,?_,?_⟩
  · rw [hform,Confinement.det_eq _ hz.ne'];exact mul_pos_of_neg_of_neg (neg_neg_of_pos hz) hv
  rw [Params.mark_trace (w.range t) hz he]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
    (by linarith)) hz.le

theorem marks_equal (h : Positive.Represents p b) (s : Flights p) (hp : Conditions p)
    (ht : t ∈ Icc 0 1) {u v : Plane} (hu : 0 ≤ u.2) (hv : 0 ≤ v.2)
    (h₁ : (g.shift p t).field.eval u = 0) (h₂ : (g.shift p t).field.eval v = 0) : u = v := by
  have h₃ := (w.mark_bounds h s hp ht hu h₁).1.1
  have h₄ := (w.mark_bounds h s hp ht hv h₂).1.1
  have hU := Params.nullcline_of_mark h₃ h₁
  have hV := Params.nullcline_of_mark h₄ h₂
  rw [hU,Params.field_nullcline _ h₃.ne'] at h₁
  rw [hV,Params.field_nullcline _ h₄.ne'] at h₂
  rw [hU,hV,w.roots_equal h s hp ht h₃ h₄ (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)]

end StraightRise
end
end FourCycles.One.Stable


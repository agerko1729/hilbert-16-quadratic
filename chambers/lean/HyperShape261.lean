import DuetHyper261

/-! Index and shape conditions on the two marked roots and
their residual monic quadratic. -/
open Set
noncomputable section
namespace Chambers.Duet.Hyper
open Chambers.Chart
variable {f : Coeff} {p q : Plane}

theorem two_of_index (hi : ¬badInfinity f) (hs : SimpleZeros f) (hl : leadingTag f = 0)
    (hp : p ∈ marks f) (hq : q ∈ marks f) (hn : q ≠ p) :
    ∀ z ∈ zeros f, z ≠ p → z ≠ q → det f z < 0 := by
  have hr := ((infinity_regular_iff _).mp hi).1
  have hf := Zeros.finite hr hs
  obtain ⟨ha,hb⟩ := Zeros.index_sum hr hs
  rw [hl] at hb
  intro z hz hz' hz''
  by_contra! hd
  let S := Zeros.saddles f
  have hp' : p ∉ S := fun he => hp.2.not_gt he.2
  have hq' : q ∉ insert p S := fun he => he.elim hn (fun he => hq.2.not_gt he.2)
  have he' : z ∉ insert q (insert p S) := fun he => he.elim hz'' (fun h => h.elim hz' (fun he => he.2.not_ge hd))
  have hS : S ⊆ zeros f := fun _ he => he.1
  have ht := hf.subset hS
  have hh := ncard_le_ncard (insert_subset hz (insert_subset hq.1 (insert_subset hp.1 hS))) hf
  rw [ncard_insert_of_notMem he' ((ht.insert p).insert q),ncard_insert_of_notMem hq' (ht.insert p),
    ncard_insert_of_notMem hp' ht] at hh
  change S.ncard+1+1+1 ≤ (zeros f).ncard at hh
  unfold S at hh; omega

namespace Data
variable {w : Data}

structure Shape (w : Data) : Prop extends Setup w where
  side : (w.k < 1 ∧ 0 < (w.x*w.y)*w.s) ∨ (1 < w.k ∧ w.x*w.y < 0 ∧ w.gap < 0)
  first : 0 < w.x*(w.x-w.y)*w.Q w.x
  second : 0 < w.y*(w.y-w.x)*w.Q w.y
  order : w.x*w.y < 0 ∨ w.y < w.x

theorem gap_pos (h : w.gap < 0) (t : ℝ) : 0 < w.Q t := by
  unfold gap Q at *
  nlinarith only [h,sq_nonneg (2*t+w.r)]

theorem Setup.c_sign (h : Setup w) :
    (0 < w.c ↔ 0 < w.x*w.y*w.s) ∧ (w.c < 0 ↔ w.x*w.y*w.s < 0) := by
  have he : w.c = (w.k/w.a^2)*(w.x*w.y*w.s) := by unfold c; ring
  have hp := div_pos h.hk (sq_pos_of_ne_zero h.ha)
  rw [he]
  exact ⟨mul_pos_iff_of_pos_left hp,fun hh => neg_of_mul_neg_right hh hp.le,mul_neg_of_pos_of_neg hp⟩

theorem Shape.form (h : Shape w) : Form w.make := by
  rw [make,rect_form]
  rcases h.side with ⟨ha,hb⟩|⟨ha,hb,hc⟩
  · exact .inl ⟨h.hk,ha,h.toSetup.c_sign.1.mpr hb⟩
  have hd : 0 < w.s := by simpa [Q] using gap_pos hc 0
  exact .inr ⟨ha,h.toSetup.c_sign.2.mpr (mul_neg_of_neg_of_pos hb hd)⟩

theorem Setup.first (h : Setup w) : 0 < w.x*(w.x-w.y)*w.Q w.x ↔ 0 < det w.make w.p := by
  have he : w.k*(w.x*(w.x-w.y)*w.Q w.x)=w.x^2*det w.make w.p := by linear_combination -w.x*h.dp
  rw [←mul_pos_iff_of_pos_left h.hk,he,mul_pos_iff_of_pos_left (sq_pos_of_ne_zero h.hx)]
theorem Setup.second (h : Setup w) : 0 < w.y*(w.y-w.x)*w.Q w.y ↔ 0 < det w.make w.q := by
  have he : w.k*(w.y*(w.y-w.x)*w.Q w.y)=w.y^2*det w.make w.q := by linear_combination -w.y*h.dq
  rw [←mul_pos_iff_of_pos_left h.hk,he,mul_pos_iff_of_pos_left (sq_pos_of_ne_zero h.hy)]

theorem Setup.other (h : Setup w) {z : Plane} (hz : z ∈ zeros w.make) (hp : z ≠ w.p) (hq : z ≠ w.q) :
    z.1 ≠ w.x ∧ z.1 ≠ w.y ∧ w.Q z.1 = 0 ∧ z.1*det w.make z = w.k*(z.1-w.x)*(z.1-w.y)*(2*z.1+w.r) := by
  obtain ⟨hn,he⟩ := w.rectangular.point hz h.ha
  have hx : z.1 ≠ w.x := fun e => hp (he.trans (congrArg (pt w.a) e))
  have hy : z.1 ≠ w.y := fun e => hq (he.trans (congrArg (pt w.a) e))
  have hh := (w.rectangular.root hn).mp (he ▸ hz)
  have hd := w.rectangular.determinant hn hh
  rw [h.poly] at hh
  have ht := (mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (mul_ne_zero h.hk.ne' (sub_ne_zero.mpr hx)) (sub_ne_zero.mpr hy))
  rw [←he,h.der,ht] at hd
  exact ⟨hx,hy,ht,by linarith only [hd]⟩

theorem Shape.simple (h : Shape w) : SimpleZeros w.make := by
  intro z hz
  by_cases hp : z = w.p
  · rw [hp]; exact (h.toSetup.first.mp h.first).ne'
  by_cases hq : z = w.q
  · rw [hq]; exact (h.toSetup.second.mp h.second).ne'
  obtain ⟨hx,hy,hd,he⟩ := h.toSetup.other hz hp hq
  rcases h.side with ⟨_,hs⟩|⟨_,_,hh⟩
  swap; exact ((gap_pos hh _).ne' hd).elim
  intro hm
  rw [hm,mul_zero] at he
  have ht := (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (mul_ne_zero h.hk.ne' (sub_ne_zero.mpr hx)) (sub_ne_zero.mpr hy))
  have hh (t : ℝ) : 0 ≤ w.Q t := by
    have hg : w.Q t = (t-z.1)^2 := by unfold Q at *; linear_combination hd+(t-z.1)*ht
    rw [hg]; exact sq_nonneg _
  have hs' : 0 ≤ w.s := by simpa [Q] using hh 0
  have h₁ := pos_of_mul_pos_left h.first (hh _)
  have h₂ := pos_of_mul_pos_left h.second (hh _)
  nlinarith only [mul_pos h₁ h₂,mul_nonneg (pos_of_mul_pos_left hs hs').le (sq_nonneg (w.x-w.y))]

theorem Shape.base (h : Shape w) : Tilt.Base w.make w.p w.q := by
  have hp : w.p ∈ marks w.make := ⟨h.toSetup.roots.1,h.toSetup.first.mp h.first⟩
  have hq : w.q ∈ marks w.make := ⟨h.toSetup.roots.2,h.toSetup.second.mp h.second⟩
  refine ⟨h.form,hp,hq,?_,h.hn,h.toSetup.ny⟩
  rcases h.side with ⟨hh,_⟩|⟨_,_,hh⟩
  · have hl : leadingTag w.make = 0 := by
      rcases h.form.tags with h'|h'
      · exact h'.2.2.2
      exact (hh.not_gt h'.1).elim
    exact two_of_index h.form.infty.1 h.simple hl hp hq (fun he => h.hn (congrArg Prod.fst he))
  intro z hz hp hq
  exact ((gap_pos hh _).ne' (h.toSetup.other hz hp hq).2.2.1).elim

end Data
end Chambers.Duet.Hyper

import AscendProfile261
import PositiveTests261

/-! The closed domain estimates on the marked side contradict the
necessary tests for a neutral orbit on the opposite side. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles Saddle One
variable {p : Params} {b : Positive.Profile}

structure Box (p : Params) (b : Positive.Profile) : Prop extends Positive.Represents p b where
  large : 1/3 < p.q
  radius : p.A ≤ largeRadius p
  left : p.A ≤ b.ρ
  cutoff : (1+2*index p)^2 ≤ b.S
  right : 4*b.ρ^2 ≤ 9*index p*p.A ∨ b.ρ ≤ 2*p.A

namespace Box

theorem basic (h : Box p b) : 0<p.A ∧ 0<p.q ∧ p.q<1 :=
  ⟨h.A ▸ b.A_pos,h.q ▸ b.q_pos,h.q ▸ b.q_lt⟩
theorem idx (h : Box p b) : 0< index p ∧ index p<2 :=
  ⟨div_pos (sub_pos.mpr h.basic.2.2) h.basic.2.1,
   (div_lt_iff₀ h.basic.2.1).mpr (by change 1-p.q < _; linarith [h.large])⟩
theorem one (h : Box p b) : 1<b.S := by nlinarith only [h.idx.1,h.cutoff]
theorem hp (h : Box p b) : p.saddleRange :=
  p.saddleRange_of_positive h.basic.1 h.basic.2.1 h.basic.2.2
theorem mirror (h : Box p b) : p.flipped.saddleRange :=
  p.flipped.saddleRange_of_positive (one_div_pos.mpr h.basic.1) h.basic.2.1 h.basic.2.2
theorem up (h : Box p b) : 0<b.flip.d := by
  rw [b.flip_d]
  exact div_pos (sub_pos.mpr h.one) b.A_pos
theorem roof (h : Box p b) : largeRadius p<2 := by
  unfold largeRadius
  rw [div_lt_iff₀ (by linarith [h.idx.1])]
  linarith [h.idx.2]

theorem of_domain (h : Positive.Represents p b) (hd : 0<b.d) (hx : SourceDomain p b) : Box p b := by
  have ha := h.A ▸ b.A_pos
  have hk := h.q ▸ b.q_lt
  have hq := h.q ▸ b.q_pos
  have hi : 0< index p := div_pos (sub_pos.mpr hk) hq
  have hr : p.A ≤ b.ρ := by unfold Positive.Profile.d at hd;rw [h.A] at hd;linarith
  refine ⟨h,hx.q,hx.radius.le,hr,by rw [←cutoff_eq h];exact hx.cutoff.le,?_⟩
  rcases le_or_gt p.A (index p) with he|he
  · left
    have hv := pow_le_pow_left₀ b.ρ_pos.le (hx.lower he).le 2
    nlinarith only [hv,Real.sq_sqrt (mul_nonneg hi.le ha.le)]
  exact .inr (hx.upper he).le

theorem incompatible (h : Box p b) (hv : 1/p.A < largeRadius p) :
    b.ρ / p.A < (1+2*index p)^2 := by
  have ha := h.basic.1
  have hA : 1/2<p.A := by linarith only [(div_lt_iff₀ ha).mp (hv.trans h.roof)]
  have hx : 1<largeRadius p := by
    rcases lt_or_ge 1 p.A with hg|hg
    · exact hg.trans_le h.radius
    have he : 1 ≤ 1 / p.A := (le_div_iff₀ ha).mpr (by simpa using hg)
    exact he.trans_lt hv
  have hi : 1/3< index p := by
    unfold largeRadius at hx
    rw [lt_div_iff₀ (by linarith [h.idx.1])] at hx
    linarith only [hx]
  have ht : 2 < (1+2*index p)^2 := by nlinarith only [hi]
  rcases h.right with hr|hr
  swap
  · exact ((div_le_iff₀ ha).mpr hr).trans_lt ht
  rcases lt_or_ge (index p) (1/2) with hu|hu
  · have hp := mul_lt_mul_of_pos_right (hu.trans hA) ha
    have hb : b.ρ≤2*p.A := by nlinarith only [hp,hr,ha]
    exact ((div_le_iff₀ ha).mpr hb).trans_lt ht
  have hp := mul_lt_mul_of_pos_right (show index p < 4*p.A by linarith [h.idx.2]) ha
  have hb : b.ρ≤3*p.A := by nlinarith only [hp,hr,ha]
  exact ((div_le_iff₀ ha).mpr hb).trans_lt (by nlinarith only [hu])

theorem strict (h : Box p b) {G : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (hΓ : G ⊆ upperHalfPlane) (hP : ReturnAt p.flipped.field G P r) : deriv P r < 1 := by
  by_contra! hn
  obtain ⟨_,_,hi|hi⟩ := ChamberInputs.positive_source_domain h.mirror h.toRepresents.flip h.up hΓ hP hn
  · have hx := hi.cutoff
    rw [cutoff_eq h.toRepresents.flip] at hx
    change (1+2*index p)^2 < b.ρ/b.A at hx
    rw [h.A] at hx
    exact (h.incompatible hi.radius).not_gt hx
  exact h.large.not_ge hi.1

end Box
end Chambers.Ascend

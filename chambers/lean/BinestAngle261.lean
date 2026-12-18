import BinestMargin261

/-! Negativity of the remaining angular discriminant along
the secant perturbation follows from a convex quadratic. -/
open Set
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine
def G (w : Data) (c : ℝ) := (w.right-2*w.q*w.Z+c*w.B*w.W)^2+4*w.q*w.Z*(w.k+w.V)
def gap (w : Data) := w.right^2+4*(1-w.q)*w.C
theorem G_zero (w : Data) : w.G 0=w.gap := by unfold G gap k C Z V;ring
theorem right_drift (w : Data) : w.right=w.P*w.Z-w.B*w.drift := by unfold right half Z drift;ring
variable {w : Data} {t : ℝ}
theorem Roots.G_end (h : w.Roots) : w.G w.target=w.Z^2+4*w.q*w.Z*(w.k+w.V) := by
  unfold G
  rw [mul_right_comm w.target,h.target,right_drift]
  unfold P;ring

theorem Band.anti (h : w.Band w.right) (hq : w.q < 0) : w.P*w.drift ≤ 0 := by
  have he := h.order.1
  have hu := h.valid.roots
  apply nonpos_of_mul_nonpos_right _ (mul_pos (neg_pos.mpr hq) (add_pos hu.A hu.B))
  unfold slope left right at he
  unfold drift
  linarith only [he]

theorem Band.end_neg (h : w.Band w.right) (hq : w.q < 0) : w.G w.target < 0 := by
  have hu := h.valid.roots
  have hZ : 0 < w.Z := mul_pos hu.A hu.B
  rw [hu.G_end]
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul h.valid.orient.ne') with hp|hp
  · have he : w.Z < w.k+w.V := by
      have hh := hu.far hq
      exact ((mul_lt_mul_of_pos_right hh.1 hu.B).trans (mul_lt_mul_of_pos_left hh.2 hu.X)).trans
        (lt_add_of_pos_left _ hu.k)
    have hi : 4*w.q*w.Z < -w.Z := by unfold P at hp;linarith only [hZ,mul_neg_of_neg_of_pos hp hZ]
    have hz := mul_lt_mul_of_pos_right hi (hZ.trans he)
    linarith only [hz,mul_lt_mul_of_pos_left he hZ]
  have ht := nonpos_of_mul_nonpos_right (h.anti hq) hp
  have he : w.Z ≤ w.right-2*w.q*w.Z := by
    rw [right_drift];unfold P
    linarith only [mul_nonpos_of_nonneg_of_nonpos hu.B.le ht]
  have hd := (h.valid.shape.resolve_right (fun he => hq.not_gt he.1)).2
  change w.gap<0 at hd
  rw [←G_zero] at hd
  unfold G at hd
  linarith only [hd,pow_le_pow_left₀ hZ.le he 2]

theorem mix_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < (1-t)*a+t*b := by
  rcases ht.1.eq_or_lt with rfl|h
  · simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hb)

theorem Band.angle (h : w.Band w.right) (hq : w.q < 0) (ht : t ∈ Icc (0:ℝ) 1) :
    w.G (t*w.target)<0 := by
  have hd : w.G 0 < 0 := by rw [G_zero];exact (h.valid.shape.resolve_right (fun e => hq.not_gt e.1)).2
  have he := mix_pos (neg_pos.mpr hd) (neg_pos.mpr (h.end_neg hq)) ht
  have hf := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (w.target*w.B*w.W))
  unfold G at he ⊢
  linarith only [he,hf]

theorem Roots.target_pos (h : w.Roots) : 0 < 1+w.target*(w.A+w.B) := by
  apply pos_of_mul_pos_left _ h.W.le
  rw [add_mul,one_mul,mul_right_comm w.target,h.target]
  have ha := mul_pos h.L (add_pos h.A h.Y)
  unfold Data.W drift;rw [k_formula]
  unfold Z rise fall
  linarith only [ha,sq_pos_of_pos h.A,mul_pos h.A h.B]
theorem Roots.coords_pos (h : w.Roots) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < 1+t*w.target*w.B ∧ 0 < 1+t*w.target*(w.A+w.B) := by
  have ha := mix_pos zero_lt_one h.target_pos ht
  have hb : 0 < 1+t*w.target*(w.A+w.B) := by linarith only [ha]
  refine ⟨?_,hb⟩
  apply pos_of_mul_pos_left _ (add_pos h.A h.B).le
  linarith only [mul_pos hb h.B,h.A]
end Chambers.Binest.Data

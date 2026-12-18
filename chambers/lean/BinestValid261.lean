import BinestRoll261
import BinestAngle261

/-! The new rectangular chart stays inside the same
one-direction test throughout the perturbation. -/
open Set
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine
variable {w : Data} {t c : ℝ}

theorem gap_split (w : Data) : w.gap=(w.k+w.q*(w.Z+w.V))^2+4*(1-w.q)*w.q*w.Z*w.V := by
  unfold gap k Z V C;ring
set_option maxHeartbeats 1300000 in
theorem gap_roll (hn : 0<w.n c) (hv : 0<w.v c) :
    (w.roll c).gap=(w.e c/w.n c)^2*w.G c := by
  have h₁ : (w.roll c).Z=w.e c*w.Z/w.n c := by unfold roll Z;dsimp only;ring
  have h₂ : w.right=w.k+w.q*(w.Z+w.V) := by unfold k;ring
  rw [gap_split,roll_k hn hv,roll_V _ _ hv,h₁,show (w.roll c).q=w.q/w.n c from rfl]
  unfold v G W
  rw [h₂]
  field_simp
  unfold j n
  ring

theorem Roots.map_pos (h : w.Roots) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < w.n (t*w.target) ∧ 0 < w.e (t*w.target) := by
  obtain ⟨hn,he⟩ := h.coords_pos ht
  change 0 < w.n (t*w.target) at hn
  refine ⟨hn,?_⟩
  apply pos_of_mul_pos_left _ hn.le
  rw [e,add_mul,one_mul,div_mul_cancel₀ _ hn.ne']
  unfold n;linarith only [he]

theorem Roots.eta (h : w.Roots) (t : ℝ) : w.eta (t*w.target)= -(1-t)*w.drift := by
  rw [Data.eta,mul_assoc,h.target];ring

theorem Band.same_P (h : w.Band w.right) (hq : w.q < 0) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < w.P*(w.roll (t*w.target)).P := by
  have hn := (h.valid.roots.map_pos ht).1
  have he := mix_pos (mul_self_pos.mpr (left_ne_zero_of_mul h.valid.orient.ne')) (h.margin hq) ht
  apply pos_of_mul_pos_left _ hn.le
  rw [show w.P*(w.roll (t*w.target)).P*w.n (t*w.target)=w.P*(w.P+t*w.target*w.B) by
    unfold P roll;dsimp only
    field_simp;unfold n;ring]
  linarith only [he]

theorem Roots.positive_wall (h : w.Roots) (hn : w.P ≠ 0) (ht : 0 ≤ w.P*tr w.wall w.a) :
    0 < w.P*w.right := by
  rw [wall,rateL _ h.A.ne',←mul_div_assoc] at ht
  have he := (le_div_iff₀ h.A).mp ht
  unfold left right at he
  have hh : w.P*w.drift ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (add_pos h.A h.B)
    unfold drift;linarith only [he]
  rw [right_drift]
  have hZ : 0 < w.Z := mul_pos h.A h.B
  linarith only [mul_pos (sq_pos_of_ne_zero hn) hZ,mul_nonpos_of_nonpos_of_nonneg hh h.B.le]

theorem Band.roll_valid (h : w.Band w.right) (hq : w.q<0) (ht : t ∈ Icc (0:ℝ) 1) :
    (w.roll (t*w.target)).Valid (w.roll (t*w.target)).right := by
  let c := t*w.target
  let z := w.roll c
  have hr := h.valid.roots
  obtain ⟨hn,he⟩ := hr.map_pos ht
  have hv := hr.vpos hq hn he
  have hu := hr.rolled hq hn he
  refine ⟨hu,.inl ⟨div_neg_of_neg_of_pos hq hn,?_⟩,?_⟩
  · change z.gap<0
    rw [gap_roll hn hv]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (div_pos he hn)) (h.angle hq ht)
  have hs := h.same_P hq ht
  have hp := roll_push hn he hv
  have ha : act (w.mat c) w.a+w.vec c = z.a := loc_a hn he hr
  have hb : 0 ≤ w.P*tr z.wall z.a := by
    rw [←ha,(hp.eigenvalues w.a).1,altL _ hr.A.ne',←mul_assoc,hr.eta]
    apply mul_nonneg _ (add_pos zero_lt_one (mul_pos hr.B (w.sides hr).1)).le
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (h.anti hq)]
  apply hu.positive_wall (right_ne_zero_of_mul hs.ne')
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero (left_ne_zero_of_mul hs.ne'))
  change 0 < w.P*z.P at hs
  change 0 ≤ w.P^2*(z.P*tr z.wall z.a)
  linarith only [mul_nonneg hs.le hb]
end Chambers.Binest.Data

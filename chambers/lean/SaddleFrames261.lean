import AffineZeros261
import Leading261
import Directions261
import Index261

/-! The independent right and left actions preserve sign information
about Jacobians when the matrices have positive determinant. We use
the left action only on the algebraic data. -/
open Set Function
noncomputable section
namespace Chambers.SaddleForm
open Chambers.Affine

def matrix (f : Coeff) (p : Plane) (w : ℝ) : Matrix2 :=
  ((f 1*w+2*f 3*p.1+f 4*p.2, f 7*w+2*f 9*p.1+f 10*p.2),
   (f 2*w+f 4*p.1+2*f 5*p.2, f 8*w+f 10*p.1+2*f 11*p.2))

theorem at_one (f : Coeff) (p : Plane) : determinant (matrix f p 1) = det f p := by
  unfold determinant wedge matrix det; ring

theorem at_zero (f : Coeff) (p : Plane) : determinant (matrix f p 0) = (field f).H p := by
  rw [field_halfJac]
  unfold determinant wedge matrix Binary.halfJac
  ring

theorem neg_iff (f : Coeff) :
    leadingTag f = -2 ↔ ∀ p ≠ 0, determinant (matrix f p 0) < 0 := by
  simp only [at_zero,negative_definite]

theorem infinity_good {f : Coeff} (h : leadingTag f = -2) : ¬ badInfinity f := by
  have ht := (Binary.negativeClass_iff).mp h
  apply infinity_regular _ (negative_delta_pos f h).ne'
  exact (leading_polynomial f).mpr (.inl ht.1.ne)

theorem nonzero_act {N : Matrix2} (h : determinant N ≠ 0) {p : Plane} (hp : p ≠ 0) :
    act N p ≠ 0 := by
  intro hh
  exact hp (by rw [← inv_act N p h,hh,act_zero])

theorem left_spec (f : Coeff) (N : Matrix2) (p : Plane) (w : ℝ) :
    hom (leftPair f N) p w = act N (hom f p w) :=
  leftPair_spec f N (p,w)

theorem right_spec (f : Coeff) (N : Matrix2) (u p : Plane) (w : ℝ) :
    hom (rightPair f N u) p w = hom f (act N p + w • u) w :=
  rightPair_spec f N u (p,w)

theorem vel_left (f : Coeff) (N : Matrix2) (p : Plane) :
    vel (leftPair f N) p = act N (vel f p) := left_spec _ _ _ _

theorem vel_right (f : Coeff) (N : Matrix2) (u p : Plane) :
    vel (rightPair f N u) p = vel f (act N p + u) := by
  simpa only [vel,one_smul] using right_spec f N u p 1

private theorem center (f : Coeff) (p v : Plane) (w : ℝ) :
    act (matrix f p w) v = (1/2 : ℝ) • (hom f (p+v) w - hom f (p-v) w) := by
  ext <;> simp [act,matrix,hom] <;> ring

theorem left_deriv (f : Coeff) (N : Matrix2) (p : Plane) (w : ℝ) :
    determinant (matrix (leftPair f N) p w) = determinant N * determinant (matrix f p w) := by
  rw [←det_comp]
  congr 1
  apply act_ext
  intro v
  rw [act_comp,center,center,act_scale,act_sub,left_spec,left_spec]

theorem right_deriv (f : Coeff) (N : Matrix2) (u p : Plane) (w : ℝ) :
    determinant (matrix (rightPair f N u) p w) =
      determinant (matrix f (act N p + w • u) w) * determinant N := by
  rw [←det_comp]
  congr 1
  apply act_ext
  intro v
  rw [act_comp,center,center,right_spec,right_spec,act_add,act_sub]
  rw [add_right_comm (act N p) (act N v),
    show act N p - act N v + w • u = act N p + w • u - act N v by abel]

theorem det_left (f : Coeff) (N : Matrix2) (p : Plane) :
    det (leftPair f N) p = determinant N * det f p := by
  simpa only [at_one] using left_deriv f N p 1

theorem det_right (f : Coeff) (N : Matrix2) (u p : Plane) :
    det (rightPair f N u) p = det f (act N p + u) * determinant N := by
  simpa only [at_one,one_smul] using right_deriv f N u p 1

def allNeg (f : Coeff) := ∀ p, vel f p = 0 → det f p < 0

def domain : Set Coeff := {f | allNeg f ∧ leadingTag f = -2}

theorem right_closed {f : Coeff} (hf : f ∈ domain) {N : Matrix2}
    (hN : 0 < determinant N) (u : Plane) : rightPair f N u ∈ domain := by
  refine ⟨?_,(neg_iff _).mpr ?_⟩
  · intro p hp
    rw [vel_right] at hp
    rw [det_right]
    exact mul_neg_of_neg_of_pos (hf.1 _ hp) hN
  · intro p hp
    rw [right_deriv,zero_smul,add_zero]
    exact mul_neg_of_neg_of_pos ((neg_iff f).mp hf.2 _ (nonzero_act hN.ne' hp)) hN

theorem count_zeros {f : Coeff} (h : f ∈ domain) : (zeros f).ncard = 2 := by
  have h₁ := (infinity_regular_iff f).mp (infinity_good h.2)
  have h₂ : SimpleZeros f := fun p hp => (h.1 p hp).ne
  have h₃ : Zeros.saddles f = zeros f := by
    ext p
    exact ⟨fun hh => hh.1,fun hh => ⟨hh,h.1 _ hh⟩⟩
  have hi := (Zeros.index_sum h₁.1 h₂).2
  rw [h₃,h.2] at hi
  omega

theorem placement {f : Coeff} (h : f ∈ domain) :
    ∃ (N : Matrix2) (u : Plane), 0 < determinant N ∧
      vel (rightPair f N u) (1,0) = 0 ∧ vel (rightPair f N u) (-1,0) = 0 := by
  obtain ⟨p,q,hn,he⟩ := ncard_eq_two.mp (count_zeros h)
  have hp : p ∈ zeros f := by simp [he]
  have hq : q ∈ zeros f := by simp [he]
  let v := (2:ℝ)⁻¹ • (p-q)
  let u := (2:ℝ)⁻¹ • (p+q)
  have hv : v ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr hn)
  let N := (v,perp v)
  have hN : 0 < determinant N := by rw [determinant,wedge_perp]; exact sq_pos hv
  have ha : act N (1,0) + u = p := by ext <;> simp [act,N,v,u] <;> ring
  have hb : act N (-1,0) + u = q := by ext <;> simp [act,N,v,u] <;> ring
  refine ⟨N,u,hN,?_,?_⟩
  · rw [vel_right,ha]; exact hp
  · rw [vel_right,hb]; exact hq

end Chambers.SaddleForm

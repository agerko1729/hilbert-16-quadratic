import Duet261

/-! The common secant derivative can be aligned along the
positive horizontal direction by an elliptic linear map. A
straight segment from the identity preserves the angular factor. -/
open Set
noncomputable section
namespace Chambers.Duet
open Chambers.Affine Wheel
variable {f : Coeff} {a b t : ℝ}

def matrix (f : Coeff) (a b t : ℝ) : Matrix2 :=
  ((1-t+t*(a*f 0+b*f 6),-t*a*f 6),(t*f 6,1-t+t*a*f 0))
def shift (f : Coeff) (a b t : ℝ) := leftPair f (matrix f a b t)

theorem start (f : Coeff) (a b : ℝ) : shift f a b 0 = f := by
  rw [shift,show matrix f a b 0 = Id2 by simp [matrix,Id2],Node.left_id]

theorem cont (f : Coeff) (a b : ℝ) : Continuous (shift f a b) :=
  SaddleForm.left_cont continuous_const (by unfold matrix; fun_prop)

theorem det_pos (ha : b^2 < 4*a) (hn : f 6 ≠ 0) : 0 < determinant (matrix f a b t) := by
  by_cases hz : t = 0
  · simp [hz,matrix,determinant,wedge]
  have he : determinant (matrix f a b t) =
      (1-t+t*(a*f 0+b*f 6/2))^2+Node.Elliptic.D a b*(t*f 6)^2 := by
    unfold matrix determinant wedge Node.Elliptic.D
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (Node.Elliptic.D_pos ha)
    (sq_pos_of_ne_zero (mul_ne_zero hz hn)))

theorem sign (f : Coeff) (a b t : ℝ) (v : Plane) :
    wedge (act (matrix f a b t) v) v = t*f 6*Node.Q a b v := by
  unfold matrix wedge act Node.Q
  ring

theorem factor (hf : Node.Factored f a b) : Node.Factored (shift f a b t) a b := by
  obtain ⟨u,v,h⟩ := hf
  have hp := h (1,0)
  have hq := h (0,1)
  have hr := h (1,1)
  have hs := h (-1,1)
  simp only [ang_cubic,Node.Q,Binary.cubic] at hp hq hr hs
  have h₁ : f 9 = a*u := by linarith only [hp]
  have h₂ : f 10 = f 3 + a*v+b*u := by linarith only [hr,hs,hq]
  have h₃ : f 11 = f 4 + u+b*v := by linarith only [hr,hs,hp]
  have h₄ : f 5 = -v := by linarith only [hq]
  refine ⟨(1-t+t*a*f 0)*u-t*f 6*f 3,(1-t+t*a*f 0)*v-t*f 6*(f 4+u),?_⟩
  intro p
  rw [ang,shift,SaddleForm.left_spec]
  unfold matrix Node.Q act hom
  rw [h₁,h₂,h₃,h₄]
  ring

theorem roots (hf : Node.Factored f a b) (hd : b^2 < 4*a)
    (hl : LeadingRegular f) (hn : f 6 ≠ 0) :
    ¬badInfinity (shift f a b t) ∧ angularTag (shift f a b t) = 1 := by
  have hh : LeadingRegular (shift f a b t) := Node.left_regular (det_pos hd hn).ne' hl
  have ht := Node.factored_delta (factor hf) hd hh
  exact ⟨infinity_regular hh ht.ne,ite_eq_right ht.not_gt⟩

theorem center (f : Coeff) (a b t : ℝ) : (shift f a b t 0,shift f a b t 6) =
    ((1-t)*f 0+t*Node.Q a b (f 0,f 6),(1-t)*f 6) := by
  have h := SaddleForm.vel_left f (matrix f a b t) 0
  simp only [vel,hom,one_pow,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_pow two_ne_zero,add_zero,mul_one] at h
  unfold shift
  rw [h]
  ext <;> simp [matrix,Node.Q,act] <;> ring

theorem trace_shift (f : Coeff) (a b t : ℝ) (p : Plane) :
    tr (shift f a b t) p = (1-t)*tr f p+t*tr (shift f a b 1) p := by
  rw [←trace_jac,←trace_jac,←trace_jac,shift,shift,Node.jac_left,Node.jac_left]
  unfold trace matrix compose act
  ring

theorem endpoint_trace (hf : Pair f L R) (hd : b^2 < 4*a) (hn : f 6 ≠ 0) :
    0 < tr (shift f a b 1) L ∧ tr (shift f a b 1) R < 0 := by
  let g := shift f a b 1
  let W := Node.Q a b (f 0,f 6)
  have hw : 0 < W := Node.Q_pos hd (fun he => hn (congrArg Prod.snd he))
  have hv (x : ℝ) : (jac g (x,0)).1 = (-2*x*W,0) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hf.coeffs
    unfold g shift
    rw [Node.jac_left]
    ext <;> simp [compose,act,jac,matrix,W,Node.Q,h₁,h₂,h₃,h₄] <;> ring
  have hpos (x : Plane) (h : 0 < det f x) : 0 < determinant (jac g x) := by
    rw [determinant_jac,show g = leftPair f (matrix f a b 1) from rfl,SaddleForm.det_left]
    exact mul_pos (det_pos hd hn) h
  have ha := hpos _ hf.source.2.1
  have hb := hpos _ hf.sink.2.1
  change 0 < trace (jac g L) ∧ trace (jac g R) < 0
  unfold L R determinant trace wedge at *
  simp only [hv,zero_mul,sub_zero] at ha hb ⊢
  constructor
  · have hu := pos_of_mul_pos_right ha (by linarith only [hw])
    linarith only [hu,hw]
  have hu := neg_of_mul_pos_right hb (by linarith only [hw])
  linarith only [hu,hw]

theorem mix_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc 0 1) : 0 < (1-t)*x+t*y := by
  rcases ht.1.eq_or_lt with h|h
  · simpa [←h] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)

theorem Pair.shifted (h : Pair f L R) (hd : b^2 < 4*a) (hn : f 6 ≠ 0) (ht : t ∈ Icc 0 1) :
    Pair (shift f a b t) L R := by
  obtain ⟨ha,hb⟩ := endpoint_trace h hd hn
  have hp : 0 < tr (shift f a b t) L := by rw [trace_shift]; exact mix_pos h.source.2.2 ha ht
  have hq : tr (shift f a b t) R < 0 := by
    rw [trace_shift]
    linarith only [mix_pos (neg_pos.mpr h.sink.2.2) (neg_pos.mpr hb) ht]
  exact h.left (det_pos hd hn) hp hq

end Chambers.Duet

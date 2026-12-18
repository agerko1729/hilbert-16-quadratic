import TwinFrame261
import CapMulti261

/-! Simultaneous alignment of two secants by a linear map
preserving the positive definite factor of the angular cubic. -/
open Set
noncomputable section
namespace Chambers.AlignTrio
open Chambers.Affine Wheel
variable {a b c d t : ℝ} {p q v w : Plane} {f : Coeff}

def matrix (a b c d : ℝ) : Matrix2 := ((c+b*d,-a*d),(d,c))
def turn (f : Coeff) (a b c d : ℝ) := leftPair f (matrix a b c d)
def path (f : Coeff) (a b c d t : ℝ) := turn f a b (1-t+t*c) (t*d)

theorem start (f : Coeff) (a b c d : ℝ) : path f a b c d 0 = f := by
  simp [path,turn,show matrix a b 1 0 = Id2 by simp [matrix,Id2],Node.left_id]
theorem finish (f : Coeff) (a b c d : ℝ) : path f a b c d 1 = turn f a b c d := by simp [path]
theorem cont (f : Coeff) (a b c d : ℝ) : Continuous (path f a b c d) :=
  SaddleForm.left_cont continuous_const (by unfold matrix; fun_prop)

theorem direct (h : b^2 < 4*a) (hd : d ≠ 0) : 0 < determinant (matrix a b c d) := by
  have he : determinant (matrix a b c d) = (c+b*d/2)^2+Node.Elliptic.D a b*d^2 := by
    unfold matrix determinant wedge Node.Elliptic.D
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (Node.Elliptic.D_pos h) (sq_pos_of_ne_zero hd))

theorem sign (a b c d : ℝ) (v : Plane) :
    wedge (act (matrix a b c d) v) v = d*Node.Q a b v := by
  unfold matrix wedge act Node.Q; ring

theorem factor (hf : Node.Factored f a b) : Node.Factored (turn f a b c d) a b := by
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
  refine ⟨c*u-d*f 3,c*v-d*(f 4+u),?_⟩
  intro p
  rw [ang,turn,SaddleForm.left_spec]
  unfold matrix Node.Q act hom
  rw [h₁,h₂,h₃,h₄]
  ring

theorem solve (h : b^2 < 4*a) (ht : 0 < d*wedge v w) :
    ∃ c l : ℝ, 0 < l ∧ act (matrix a b c d) w = l • v := by
  have hn := right_ne_zero_of_mul ht.ne'
  have hw : w ≠ 0 := fun e => hn (by simp [wedge,e])
  let t := d/wedge v w
  have hp : 0 < t := by unfold t; exact div_pos_iff.mpr (mul_pos_iff.mp ht)
  have hh : d = t*wedge v w := (div_mul_cancel₀ _ hn).symm
  refine ⟨t*(a*w.1*v.1+(b*w.1+w.2)*v.2),t*Node.Q a b w,mul_pos hp (Node.Q_pos h hw),?_⟩
  rw [hh]
  ext <;> simp [matrix,act,Node.Q,wedge] <;> ring

def Correct (f : Coeff) (p q : Plane) := p ∈ Zeros.sources f ∧ q ∈ Zeros.sinks f
theorem Correct.ne (h : Correct f p q) : q ≠ p := by rintro rfl; exact h.1.2.2.not_gt h.2.2.2

theorem mark (h : Correct f p q) (hp : b^2 < 4*a) (hs : d*ang f (q-p) < 0) :
    ∃ c, Correct (turn f a b c d) p q ∧ ang (turn f a b c d) (q-p) = 0 := by
  let v := q-p
  have hv : v ≠ 0 := sub_ne_zero.mpr h.ne
  have hh : 0 < d*wedge v (-hom f v 0) := by
    change d*wedge v (hom f v 0) < 0 at hs
    simp [wedge] at hs ⊢; linarith only [hs]
  obtain ⟨c,l,hl,he⟩ := solve hp hh
  let g := turn f a b c d
  have hd := direct (c:=c) hp (left_ne_zero_of_mul hs.ne)
  have hz : zeros g = zeros f := Node.left_zeros hd.ne' _
  have ha : p ∈ zeros g := hz.symm.subset h.1.1
  have hb : q ∈ zeros g := hz.symm.subset h.2.1
  have hj : hom g v 0 = -l • v := by
    rw [neg_smul,←he,act_neg,neg_neg]
    exact SaddleForm.left_spec _ _ _ _
  have ht (r : Plane) (hr : 0 < det f r) : 0 < det g r := by
    unfold g turn; rw [SaddleForm.det_left]; exact mul_pos hd hr
  have hpa := ht _ h.1.2.1
  have hqa := ht _ h.2.2.1
  obtain ⟨h1,h2⟩ := Chart.secant ha hb
  change act (jac g p) v = -hom g v 0 at h1
  change act (jac g q) v = hom g v 0 at h2
  rw [hj,neg_smul,neg_neg] at h1
  rw [hj] at h2
  have hp' := Chart.charpoly hv h1
  have hq' := Chart.charpoly hv h2
  refine ⟨c,⟨⟨ha,hpa,?_⟩,⟨hb,hqa,?_⟩⟩,?_⟩
  · exact pos_of_mul_pos_right (hp'.symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) hpa) hl.le
  · exact neg_of_mul_pos_right (hq'.symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) hqa)
      (neg_nonpos.mpr hl.le)
  change wedge v (hom g v 0) = 0
  rw [hj,wedge_scale₂,wedge_fixed,mul_zero]

end Chambers.AlignTrio

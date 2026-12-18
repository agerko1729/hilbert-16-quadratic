import SpiralCompare261
import ChartRigid261

/-! In the distinguished angular chart, shear of the first
component by the second preserves both zeros and determinants.
The oblique radial directions have opposite slopes. -/
open Set
noncomputable section
namespace Chambers.Chart.Tilt
open Chambers.Affine Wheel
variable {f : Coeff} {p : Plane} {t : ℝ}

def matrix (t : ℝ) : Matrix2 := ((1,0),(t,1))
def move (f : Coeff) (t : ℝ) := leftPair f (matrix t)

theorem unit (t : ℝ) : determinant (matrix t) = 1 := by simp [matrix,determinant,wedge]
theorem stationary (f : Coeff) : move f 0 = f := by
  rw [move,show matrix 0 = Id2 by simp [matrix,Id2],Node.left_id]
theorem cont (f : Coeff) : Continuous (move f) :=
  SaddleForm.left_cont continuous_const (by unfold matrix; fun_prop)
theorem fixed (f : Coeff) (t : ℝ) : zeros (move f t) = zeros f :=
  Node.left_zeros (by rw [unit]; norm_num) _
theorem index (f : Coeff) (t : ℝ) (p : Plane) : det (move f t) p = det f p := by
  rw [move,SaddleForm.det_left,unit,one_mul]
theorem hand (h : Rect f) (p : Plane) : (jac f p).1.2 = p.2 := by
  simp [jac,h.1,h.2.2.1,h.2.2.2.1]
theorem rate (h : Rect f) (p : Plane) (t : ℝ) : tr (move f t) p = tr f p+t*p.2 := by
  rw [←trace_jac,←trace_jac,move,Node.jac_left]
  unfold trace compose matrix act
  rw [hand h]
  ring
theorem sign (f : Coeff) (v : Plane) (w t : ℝ) :
    wedge (hom (move f t) v w) (hom f v w) = t*(hom f v w).2^2 := by
  rw [move,SaddleForm.left_spec]
  unfold wedge act matrix; ring
theorem spec (h : Rect f) (t : ℝ) : move f t =
    ![f 0+t*f 6,f 1,f 2,f 3,f 4+t,f 5,f 6,0,0,0,1,0] := by
  apply pair_inj
  funext z
  change hom (move f t) z.1 z.2 = _
  rw [move,SaddleForm.left_spec]
  obtain ⟨a,b,c,d,e⟩ := h
  ext <;> simp [pairH,hom,act,matrix,a,b,c,d,e]
  ring
theorem form (h : Form f) (t : ℝ) : Form (move f t) := by
  rw [spec h.1]
  simpa [Form,Rect,Either] using h.2

theorem oblique (h : Rect f) (ha : ang f p = 0) (hy : p.2 ≠ 0) :
    (1-f 3)*p.1^2-f 4*p.1*p.2-f 5*p.2^2 = 0 ∧ radial f (p,0) = Affine.sq p*p.1 := by
  have he : (1-f 3)*p.1^2-f 4*p.1*p.2-f 5*p.2^2 = 0 := by
    apply (mul_eq_zero.mp (show p.2*((1-f 3)*p.1^2-f 4*p.1*p.2-f 5*p.2^2) = 0 by
      simp only [ang,hom,h.2.2.1,h.2.2.2.1,h.2.2.2.2] at ha
      linear_combination ha)).resolve_left hy
  refine ⟨he,?_⟩
  simp only [radial,Affine.sq,hom,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  linear_combination -p.1*he

theorem separated (h : Rect f) (ha : 1 < f 3) (hb : f 5 < 0) : Separated f := by
  intro v w hv hw hr hs
  obtain ⟨a,b⟩ := oblique h hv (left_ne_zero_of_mul hs.ne')
  obtain ⟨c,d⟩ := oblique h hw (right_ne_zero_of_mul hs.ne')
  rw [b,d,mul_mul_mul_comm] at hr
  have hz (p : Plane) : 0 ≤ Affine.sq p := by unfold Affine.sq; positivity
  have hp := pos_of_mul_pos_right hr (mul_nonneg (hz _) (hz _))
  have he : wedge v w*((1-f 3)*(v.1*w.1)+f 5*(v.2*w.2)) = 0 := by
    unfold wedge
    linear_combination (w.1*w.2)*a-(v.1*v.2)*c
  exact (mul_eq_zero.mp he).resolve_right
    (add_neg (mul_neg_of_neg_of_pos (sub_neg.mpr ha) hp) (mul_neg_of_neg_of_pos hb hs)).ne

theorem strict (h : Rect f) (hc : f 5 ≠ 0) (hs : 0 < handed (move f t) p*t) :
    StrictFar f (move f t) p := by
  intro v hv hy
  have ha := (oblique h hv hy).1
  have hx : v.1 ≠ 0 := by
    intro h'
    simp [h',hc,hy] at ha
  rw [sign,←mul_assoc]
  apply mul_pos hs
  apply sq_pos_of_ne_zero
  simpa [hom,h.2.2.1,h.2.2.2.1,h.2.2.2.2] using mul_ne_zero hx hy

theorem regular (hf : f ∈ U) (hn : NoOrbit f) (hc : Form f)
    (hp : leadingTag f = 2 → ∀ p, vel f p = 0 → 0 ≤ det f p)
    (he : ∀ p, vel f p = 0 → 0 < det f p → 0 < tr f p*tr (move f t) p)
    (hs : ∀ p, vel f p = 0 → Node.Focus (jac (move f t) p) → 0 < handed (move f t) p*t) :
    move f t ∈ U := by
  let g := move f t
  have hg := form hc t
  have hk := fixed f t
  have ha : ¬badFinite g := by
    rintro ⟨p,hp,hd|⟨hd,ht⟩⟩
    · rw [index] at hd; exact simple_of_mem hf p (hk.subset hp) hd
    rw [index] at hd
    exact right_ne_zero_of_mul (he p (hk.subset hp) hd).ne' ht
  have h : Compare f g := by
    refine ⟨hf,hn,hk,ha,hg.infty.1,?_⟩
    intro p hp hd
    have hd' : 0 < det f p := by rw [←index f t]; exact focus_index hd
    refine ⟨hd',he p (hk.subset hp) hd',?_⟩
    intro q
    unfold vel
    rw [sign,←mul_assoc]
    exact mul_nonneg (hs p (hk.subset hp) hd).le (sq_nonneg _)
  have hl : leadingTag g = leadingTag f := Node.left_tag (by rw [unit]; norm_num) _
  rcases hc.tags with ⟨_,_,_,ht⟩|⟨ht,hu,hv⟩
  · exact h.mem (by rw [hl,ht]; norm_num)
  have h₀ : 1 < g 3 := by unfold g; rw [spec hc.1]; exact ht
  have h₁ : g 9 = 0 := hg.1.2.2.1
  have h₂ : g 10 = 1 := hg.1.2.2.2.1
  apply h.three_direction hg.infty.2 _ (by simp [ang,hom,h₁]) _ (separated hc.1 ht hu)
    (fun p hp hd => strict hc.1 hu.ne (hs _ (hk.subset hp) hd))
  · intro p hq; rw [index]; exact hp hv p (hk.subset hq)
  simp [Chambers.turn,radial,hom,h₂]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₀.le) (zero_lt_one.trans h₀).le

end Chambers.Chart.Tilt

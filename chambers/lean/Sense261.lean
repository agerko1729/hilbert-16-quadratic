import Observer261
import Source261

/-! Homogeneous radial polynomials around a zero of a quadratic field. -/
open Set Filter
noncomputable section
namespace Chambers.Sense
open Chambers.Affine
local notation "R" => Chambers.Affine.sq

def L (f : Coeff) (p v : Plane) := act (jac f p) v
def Q (f : Coeff) (v : Plane) := hom f v 0
def K (f : Coeff) (p v : Plane) := wedge v (L f p v)
def D (f : Coeff) (p v : Plane) := wedge (L f p v) (Q f v)
def Q' (f : Coeff) (v w : Plane) := act (SaddleForm.matrix f v 0) w
def K' (f : Coeff) (p v : Plane) := wedge (perp v) (L f p v) + wedge v (L f p (perp v))
def D' (f : Coeff) (p v : Plane) :=
  wedge (L f p (perp v)) (Q f v) + wedge (L f p v) (Q' f v (perp v))
def E (f : Coeff) (p v : Plane) := -K f p v * ang f v * D f p v
def E' (f : Coeff) (p v : Plane) := -(K' f p v * ang f v + K f p v * turn f v)*D f p v
  -K f p v * ang f v * D' f p v
def normE (f : Coeff) (p v : Plane) := E f p v / (R v)^4
def vector (p : Plane) (q : Space) := q.1 - q.2 • p
def speed (f : Coeff) (p : Plane) (q : Space) :=
  q.2*K f p (vector p q)+ang f (vector p q)

theorem ang_eq (f : Coeff) (v : Plane) : ang f v = wedge v (Q f v) := rfl

theorem ang_turn (f : Coeff) (v : Plane) :
    turn f v = wedge (perp v) (Q f v) + wedge v (Q' f v (perp v)) := by
  unfold turn Q Q' hom SaddleForm.matrix act perp wedge
  ring

variable {f : Coeff} {p v w : Plane} {t : ℝ}

theorem homogeneous (hv : vel f p = 0) (q : Space) :
    hom f q.1 q.2 = q.2 • L f p (vector p q) + Q f (vector p q) := by
  have hu : hom f q.1 q.2 = q.2^2 • vel f p + q.2 • L f p (vector p q) + Q f (vector p q) := by
    ext <;> simp [vel,hom,Q,L,act,jac,vector] <;> ring
  rw [hu,hv,smul_zero,zero_add]

theorem wedge_speed (hv : vel f p = 0) (q : Space) :
    wedge (vector p q) (hom f q.1 q.2) = speed f p q := by
  rw [homogeneous hv,speed,ang_eq]
  simp [K,wedge]
  ring

theorem scaled (hd : D f p v = 0) (hh : K f p v ≠ 0) (hs : K f p v + t*ang f v = 0) :
    L f p v + t • Q f v = 0 := by
  rw [ang_eq] at hs
  apply Prod.ext
  · apply (mul_left_cancel₀ hh)
    simp only [K,D,wedge,Prod.fst_add,Prod.smul_fst,smul_eq_mul,Prod.fst_zero] at *
    linear_combination (L f p v).1*hs - v.1*t*hd
  apply (mul_left_cancel₀ hh)
  simp only [K,D,wedge,Prod.snd_add,Prod.smul_snd,smul_eq_mul,Prod.snd_zero] at *
  linear_combination (L f p v).2*hs - v.2*t*hd

theorem finite_data (hv : vel f p = 0) (ht : t ≠ 0) (he : vel f (p+t • v) = 0) :
    K f p v+t*ang f v = 0 ∧ D f p v = 0 ∧ t*D' f p v = -det f (p+t • v)*R v := by
  rw [Axes.quadratic_ray hv] at he
  have hm : L f p v + t • Q f v = 0 := (smul_eq_zero.mp he).resolve_left ht
  have hm' : L f p v = -(t • Q f v) := eq_neg_of_add_eq_zero_left hm
  constructor
  · rw [K,ang_eq,hm']; simp [wedge]; ring
  constructor
  · rw [D,hm']; simp [wedge]; ring
  have ha (w : Plane) : L f (p+t • v) w = L f p w + t • Q' f v w := by
    ext <;> simp [L,Q',act,jac,SaddleForm.matrix] <;> ring
  have hb : Q' f v v = (2:ℝ) • Q f v := by
    ext <;> simp [Q',act,SaddleForm.matrix,Q,hom] <;> ring
  have hc : L f (p+t • v) v = -L f p v := by
    rw [ha,hb,hm']
    ext <;> simp <;> ring
  have hd := act_wedge (jac f (p+t • v)) v (perp v)
  rw [wedge_perp,determinant_jac] at hd
  change wedge (L f (p+t • v) v) (L f (p+t • v) (perp v)) = _ at hd
  rw [neg_mul,←hd,hc,ha,D',hm']
  simp [wedge]
  ring

theorem finite_index (hv : vel f p = 0) (ht : 0 < t) (he : vel f (p+t • v) = 0)
    (hd : det f (p+t • v) < 0) (hk : K f p v ≠ 0) (hn : v ≠ 0) :
    E f p v = 0 ∧ 0 < E' f p v := by
  obtain ⟨h₁,h₂,h₃⟩ := finite_data hv ht.ne' he
  have hx : 0 < D' f p v := (mul_pos_iff_of_pos_left ht).mp
    (h₃.symm ▸ mul_pos (neg_pos.mpr hd) (sq_pos hn))
  have hpos : 0 < -K f p v * ang f v := by
    apply (mul_pos_iff_of_pos_left ht).mp
    have hh : t*(-K f p v*ang f v) = (K f p v)^2 := by linear_combination -K f p v*h₁
    rw [hh]
    exact sq_pos_of_ne_zero hk
  refine ⟨by simp [E,h₂],?_⟩
  unfold E'
  rw [h₂]
  linarith only [mul_pos hpos hx]

theorem top_index (hs : saddle f (v,0)) (hk : K f p v ≠ 0) :
    E f p v = 0 ∧ 0 < E' f p v := by
  obtain ⟨he,_,ha,hpos⟩ := Equator.data hs
  have hv := Affine.radial_root ha
  rw [he,one_smul] at hv
  have hd : D f p v = -radial f (v,0)*K f p v := by
    unfold D K Q
    rw [hv]
    simp [wedge]; ring
  refine ⟨by simp [E,ha],?_⟩
  unfold E'
  rw [ha,hd]
  linarith only [mul_pos hpos (sq_pos_of_ne_zero hk)]

end Chambers.Sense
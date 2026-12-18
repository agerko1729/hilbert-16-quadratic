import Chord261

/-! An explicit quadratic Lyapunov function near a planar source or sink.
The radius of the collision-free collar varies continuously with the field
and the marked zero. No choice of eigenvectors is needed. -/
noncomputable section
namespace Chambers.Collar
open Chambers.Affine
local notation "R" => Chambers.Affine.sq

def dot (u v : Plane) := u.1*v.1+u.2*v.2
def mass (M : Matrix2) := R M.1+R M.2
def size (f : Coeff) := (f 3)^2+(f 4)^2+(f 5)^2+(f 9)^2+(f 10)^2+(f 11)^2

theorem nonneg (v : Plane) : 0 ≤ R v := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem cauchy (u v : Plane) : dot u v ^2 ≤ R u*R v := by
  unfold dot Affine.sq
  nlinarith only [sq_nonneg (u.1*v.2-u.2*v.1)]

theorem cauchy_matrix (M : Matrix2) (v : Plane) : R (act M v) ≤ mass M*R v := by
  unfold mass act Affine.sq
  nlinarith only [sq_nonneg (M.1.1*v.2-M.2.1*v.1),sq_nonneg (M.1.2*v.2-M.2.2*v.1)]

private theorem quad (a b c x y : ℝ) :
    (a*x^2+b*x*y+c*y^2)^2 ≤ (a^2+b^2+c^2)*(x^2+y^2)^2 := by
  nlinarith only [sq_nonneg (a*x*y-b*x^2),sq_nonneg (b*y^2-c*x*y),sq_nonneg (c*x^2-a*y^2),
    sq_nonneg (a*x*y),sq_nonneg (b*x*y),sq_nonneg (c*x*y)]

theorem cauchy_quad (f : Coeff) (v : Plane) : R (hom f v 0) ≤ size f*(R v)^2 := by
  unfold Affine.sq hom size
  linarith only [quad (f 3) (f 4) (f 5) v.1 v.2,quad (f 9) (f 10) (f 11) v.1 v.2]

def metric (f : Coeff) (p u v : Plane) :=
  det f p * dot u v + dot (act (adj (jac f p)) u) (act (adj (jac f p)) v)
def energy (f : Coeff) (p v : Plane) := metric f p v v
def C (f : Coeff) (p : Plane) := 2*((det f p)^2+(mass (adj (jac f p)))^2)*size f
def radius (f : Coeff) (p : Plane) := det f p * (tr f p * det f p)^2 / (1+C f p)

theorem lower (f : Coeff) (p v : Plane) : det f p * R v ≤ energy f p v := by
  unfold energy metric dot Affine.sq
  nlinarith only [sq_nonneg (act (adj (jac f p)) v).1,sq_nonneg (act (adj (jac f p)) v).2]

theorem estimate (f : Coeff) (p v : Plane) :
    (metric f p v (hom f v 0))^2 ≤ C f p * (R v)^3 := by
  let M := adj (jac f p)
  let w := hom f v 0
  have hs : 0 ≤ mass M := add_nonneg (nonneg _) (nonneg _)
  have h₁ := mul_le_mul (cauchy_matrix M v) (cauchy_matrix M w) (nonneg _)
    (mul_nonneg hs (nonneg _))
  have h₂ : (metric f p v w)^2 ≤ 2*((det f p)^2+mass M^2)*R v*R w := by
    have ht := mul_le_mul_of_nonneg_left (cauchy v w) (sq_nonneg (det f p))
    have hm := (cauchy (act M v) (act M w)).trans h₁
    change (det f p*dot v w + dot (act M v) (act M w))^2 ≤ _
    nlinarith only [ht,hm,sq_nonneg (det f p*dot v w-dot (act M v) (act M w))]
  have he := mul_le_mul_of_nonneg_left (cauchy_quad f v)
    (show 0 ≤ 2*((det f p)^2+mass M^2)*R v by have := nonneg v; positivity)
  exact h₂.trans (he.trans_eq (by unfold C M; ring))

theorem linear (M : Matrix2) (v : Plane) :
    determinant M*dot v (act M v)+dot (act (adj M) v) (act (adj M) (act M v)) =
      trace M*determinant M*R v := by
  unfold trace determinant adj act dot Affine.sq wedge
  ring

theorem expansion (f : Coeff) (p v : Plane) :
    vel f (p+v) = vel f p + act (jac f p) v + hom f v 0 := by
  ext <;> simp [vel,hom,act,jac] <;> ring

theorem add_right (f : Coeff) (p u v w : Plane) :
    metric f p u (v+w) = metric f p u v+metric f p u w := by
  unfold metric
  rw [act_add]
  simp [dot]; ring

theorem c_nonneg (f : Coeff) (p : Plane) : 0 ≤ C f p := by unfold C size; positivity

variable {f : Coeff} {p v : Plane}

theorem radius_pos (hd : 0 < det f p) (ht : tr f p ≠ 0) : 0 < radius f p := by
  unfold radius
  exact div_pos (mul_pos hd (sq_pos_of_ne_zero (mul_ne_zero ht hd.ne')))
    (add_pos_of_pos_of_nonneg zero_lt_one (c_nonneg _ _))

theorem essential (hv : vel f p = 0) (hd : 0 < det f p)
    (hn : v ≠ 0) (hr : energy f p v ≤ radius f p) :
    metric f p v (vel f (p+v)) ≠ 0 := by
  have hs := sq_pos hn
  have h₁ := (lower f p v).trans hr
  have h₂ := (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (c_nonneg f p))).mp h₁
  have h₃ : C f p * R v < (tr f p*det f p)^2 := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    nlinarith only [h₂,mul_pos hd hs]
  have h₄ := mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hs)
  rw [expansion,hv,zero_add,add_right]
  have hl : metric f p v (act (jac f p) v) = tr f p * det f p * R v := by
    simpa [metric,trace_jac,determinant_jac] using linear (jac f p) v
  rw [hl]
  intro he
  have he' : metric f p v (hom f v 0) = -(tr f p * det f p * R v) := by linarith only [he]
  have hc := estimate f p v
  rw [he'] at hc
  nlinarith only [hc,h₄]

theorem energy_scale (f : Coeff) (p v : Plane) (s : ℝ) :
    energy f p (s • v) = s^2 * energy f p v := by
  unfold energy metric
  rw [act_scale]
  simp [dot]; ring

theorem energy_rate {q : ℝ → Plane} {t a : ℝ} (h : HasDerivAt q (a • vel f (q t)) t) :
    HasDerivAt (fun t => energy f p (q t-p))
      (2*a*metric f p (q t-p) (vel f (q t))) t := by
  let w := fun t => q t-p
  let M := adj (jac f p)
  have hw := h.sub_const p
  have hx : HasDerivAt (fun t => (w t).1) (a*(vel f (q t)).1) t := by
    simpa [w] using hw.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (w t).2) (a*(vel f (q t)).2) t := by
    simpa [w] using hw.hasFDerivAt.snd.hasDerivAt
  have hu := (hx.const_mul M.1.1).add (hy.const_mul M.2.1)
  have hv := (hx.const_mul M.1.2).add (hy.const_mul M.2.2)
  exact ((((hx.mul hx).add (hy.mul hy)).const_mul (det f p)).add
    ((hu.mul hu).add (hv.mul hv))).congr_deriv (by
      simp only [Pi.add_apply,metric,act,dot,w,M]
      ring)

end Chambers.Collar
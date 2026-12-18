import HighPair261

/-! Moving the real part of the conjugate pair to the left.
An affine shear about the lower source puts the earlier field
inward on the entire open lower half-plane. -/
open Set
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine

theorem Separated.push {f g : Coeff} {M : Matrix2} {u : Plane} (h : Separated f) (hm : Pushes M u f g)
    (hv : ∀ p, (act M p).2 = p.2) : Separated g := by
  intro p q ha hb hr hy
  let v := act (inv M) p
  let w := act (inv M) q
  have hp : act M v = p := act_inv _ _ hm.nonsingular
  have hq : act M w = q := act_inv _ _ hm.nonsingular
  rw [←hp,←hq,act_wedge]
  rw [←hp,hm.angular] at ha
  rw [←hq,hm.angular] at hb
  rw [←hp,←hq,hv,hv] at hy
  have h₁ := (mul_eq_zero.mp ha).resolve_left hm.nonsingular
  have h₂ := (mul_eq_zero.mp hb).resolve_left hm.nonsingular
  have h₃ : 0 < Affine.sq v*Affine.sq w := mul_pos (Affine.sq_pos (by intro h; simp [h] at hy))
    (Affine.sq_pos (by intro h; simp [h] at hy))
  have h₄ := mul_pos h₃ hr
  rw [←hp,←hq,mul_mul_mul_comm,hm.rad_root h₁,hm.rad_root h₂,mul_mul_mul_comm] at h₄
  have hn : 0 ≤ Affine.sq (act M v)*Affine.sq (act M w) := by unfold Affine.sq;positivity
  rw [h _ _ h₁ h₂ (pos_of_mul_pos_right h₄ hn) hy,mul_zero]

end Chambers.Wheel

namespace Chambers.Chart.Pair.Data
open Chambers.Affine Wheel
variable (a : Data) (s : ℝ)

def shift := {a with W := a.W-s}
def matrix : Matrix2 := ((1,0),(-s*a.B,1))
def push := change (a.matrix s) (-s,0) a.F

theorem direct : determinant (a.matrix s) = 1 := by simp [matrix,determinant,wedge]
theorem frame : Pushes (a.matrix s) (-s,0) a.F (a.push s) := change_spec _ _ _ (by rw [direct];norm_num)
theorem stays (h : a.Good) : act (a.matrix s) a.R+(-s,0) = a.R := by
  have ht := h.B.ne'
  ext <;> simp [matrix,act,R,pt]
  field_simp; ring

theorem separated (h : a.Good) : Separated (a.push s) := by
  have hh : a.F 5 < 0 := by
    rcases (a.valid h).2 with hv|hv
    · exact (h.k.not_ge hv.2.1.le).elim
    exact hv.2
  exact (Tilt.separated a.rectangular h.k hh).push (a.frame s) (by intro p;simp [matrix,act])

theorem push_action (p : Plane) (z : ℝ) :
    hom (a.push s) p z = act (a.matrix s) (hom a.F (p.1+s*(z+a.B*p.2),p.2) z) := by
  let q := (p.1+s*(z+a.B*p.2),p.2)
  have hs : extFrame (a.matrix s) (-s,0) (q,z) = (p,z) := by
    rw [ext_apply]
    ext <;> simp [q,matrix,act];ring
  have hz := (a.frame s).action (q,z)
  rwa [hs] at hz

theorem inward_id (p : Plane) (z : ℝ) :
    -wedge (hom (a.shift s).F p z) (hom (a.push s) p z) =
      s*(-a.k*p.2*(z-a.A*p.2)*((p.1-a.B*z-(z+a.B*p.2)*(a.W-s))^2+
           a.h*(z+a.B*p.2)^2) +
        a.gamma*(p.1*p.2+z^2)*(p.1*p.2+z^2+s*p.2*(z+a.B*p.2))) := by
  rw [a.push_action]
  simp [shift,F,rect,P,Q,C,E,m,H,gamma,matrix,hom,wedge,act]
  ring

theorem gap (h : a.Good) : 0 < a.gamma :=
  add_pos (mul_pos (zero_lt_one.trans h.k) h.A) (mul_pos (sub_pos.mpr h.k) h.B)

theorem inward (h : a.Good) (hs : 0 < s) (ht : s^2*a.gamma < 4*a.k*a.A*a.h)
    (p : Plane) (z : ℝ) (hy : p.2*z ≤ 0) :
    wedge (hom (a.shift s).F p z) (hom (a.push s) p z) ≤ 0 ∧
      (p.2 ≠ 0 → z = 0 → wedge (hom (a.shift s).F p z) (hom (a.push s) p z) < 0) := by
  let D := (4*a.k*a.A*a.h-s^2*a.gamma)*(p.2*(z+a.B*p.2))^2
  have h₁ : 0 ≤ D := mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg _)
  have h₂ (hp : p.2 ≠ 0) (hz : z = 0) : 0 < D := by
    unfold D; rw [hz,zero_add]
    exact mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero (mul_ne_zero hp (mul_ne_zero h.B.ne' hp)))
  have hk := zero_lt_one.trans h.k
  have ha : 0 ≤ -a.k*p.2*(z-a.A*p.2) := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos hk.le hy,
      mul_nonneg (mul_pos hk h.A).le (sq_nonneg p.2)]
  have hu := mul_nonneg ha (sq_nonneg (p.1-a.B*z-(z+a.B*p.2)*(a.W-s)))
  have hv := mul_nonneg (a.gap h).le (sq_nonneg (2*(p.1*p.2+z^2)+s*p.2*(z+a.B*p.2)))
  have hw := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_pos hk h.h).le (sq_nonneg (z+a.B*p.2))) hy
  have he : s*D ≤ 4*(-wedge (hom (a.shift s).F p z) (hom (a.push s) p z)) := by
    rw [inward_id,mul_left_comm 4]
    apply mul_le_mul_of_nonneg_left _ hs.le
    unfold D
    linarith only [hu,hv,hw]
  exact ⟨by linarith only [he,mul_nonneg hs.le h₁],
    fun hp hz => by linarith only [he,mul_pos hs (h₂ hp hz)]⟩

theorem shifted (h : a.Good) (hs : 0 ≤ s) : (a.shift s).Good := by
  refine ⟨h.k,h.A,h.B,h.h,h.d,?_⟩
  have hh := h.D
  unfold D at hh ⊢;dsimp only [shift]
  linarith only [hh,mul_nonneg (mul_pos (add_pos h.A h.B) (zero_lt_one.trans h.k)).le hs]

end Chambers.Chart.Pair.Data

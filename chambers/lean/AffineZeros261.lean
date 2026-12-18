import Affine261

/-! Transfer of both hyperbolicity tests under affine changes. -/
open Set Function
noncomputable section
namespace Chambers.Affine

def jac (f : Coeff) (p : Plane) : Matrix2 :=
  ((f 1+2*f 3*p.1+f 4*p.2, f 7+2*f 9*p.1+f 10*p.2),
   (f 2+f 4*p.1+2*f 5*p.2, f 8+f 10*p.1+2*f 11*p.2))

theorem trace_jac (f : Coeff) (p : Plane) : trace (jac f p) = tr f p := rfl
theorem determinant_jac (f : Coeff) (p : Plane) : determinant (jac f p) = det f p := by
  unfold determinant wedge jac det; ring

theorem central (f : Coeff) (p v : Plane) :
    act (jac f p) v = (1/2 : ℝ) • (vel f (p+v) - vel f (p-v)) := by
  ext <;> simp [act,jac,vel,hom] <;> ring

theorem act_sub (M : Matrix2) (p q : Plane) : act M (p-q) = act M p - act M q := by
  rw [sub_eq_add_neg,act_add,act_neg,sub_eq_add_neg]

theorem act_ext {M N : Matrix2} (h : ∀ v, act M v = act N v) : M = N := by
  apply Prod.ext
  · simpa [act] using h (1,0)
  · simpa [act] using h (0,1)

def sq (p : Plane) := p.1^2 + p.2^2
def perp (p : Plane) : Plane := (-p.2,p.1)
def dang (f : Coeff) (p v : Plane) := (ang f (p+v) - ang f (p-v))/2 - ang f v

theorem sq_pos {p : Plane} (hp : p ≠ 0) : 0 < sq p := by
  by_contra! h
  unfold sq at h
  apply hp
  ext <;> simp <;> nlinarith only [h,sq_nonneg p.1,sq_nonneg p.2]

theorem wedge_perp (p : Plane) : wedge p (perp p) = sq p := by
  unfold wedge perp sq; ring

theorem dang_turn (f : Coeff) (p : Plane) : dang f p (perp p) = turn f p := by
  simp [dang,ang,hom,turn,perp]; ring

theorem polar (f : Coeff) (p v : Plane) : sq p * dang f p v =
    3*(p.1*v.1+p.2*v.2)*ang f p + wedge p v*turn f p := by
  simp [dang,ang,hom,turn,sq,wedge]; ring

theorem radial_root {f : Coeff} {p : Plane} (ha : ang f p = 0) :
    sq p • hom f p 0 = radial f (p,0) • p := by
  unfold sq radial
  unfold ang at ha
  apply Prod.ext
  · change (p.1^2+p.2^2) * (hom f p 0).1 =
      (p.1*(hom f p 0).1 + p.2*(hom f p 0).2) * p.1
    linear_combination -p.2*ha
  · change (p.1^2+p.2^2) * (hom f p 0).2 =
      (p.1*(hom f p 0).1 + p.2*(hom f p 0).2) * p.2
    linear_combination p.1*ha

theorem turn_scale (f : Coeff) (p : Plane) (s : ℝ) :
    turn f (s • p) = s^3 * turn f p := by simp [turn]; ring

theorem radial_scale (f : Coeff) (p : Plane) (s : ℝ) :
    radial f (s • p,0) = s^3 * radial f (p,0) := by simp [radial,hom]; ring

namespace Pushes
variable {M : Matrix2} {u : Plane} {f g : Coeff} (h : Pushes M u f g)
include h

theorem act_ne {p : Plane} (hp : p ≠ 0) : act M p ≠ 0 := by
  intro he
  exact hp (by rw [← inv_act M p h.nonsingular,he,act_zero])

theorem forward (p : Plane) : vel g (act M p + u) = act M (vel f p) := by
  simpa only [ext_apply,pairH,vel,one_smul] using h.action (p,1)

theorem boundary (p : Plane) : hom g (act M p) 0 = act M (hom f p 0) := by
  simpa only [ext_apply,pairH,zero_smul,add_zero] using h.action (p,0)

theorem derivative (p : Plane) : compose (jac g (act M p+u)) M = compose M (jac f p) := by
  apply act_ext
  intro v
  rw [act_comp,act_comp,central,central,act_scale,act_sub,
    ←h.forward,←h.forward, act_add,act_sub]
  rw [add_right_comm (act M p) u,show act M p + u - act M v = act M p - act M v + u by abel]

theorem eigenvalues (p : Plane) : tr g (act M p+u) = tr f p ∧ det g (act M p+u) = det f p := by
  simpa only [trace_jac,determinant_jac] using conjugate _ _ _ h.nonsingular (h.derivative p)

theorem angular (p : Plane) : ang g (act M p) = determinant M * ang f p := by
  change wedge (act M p) (hom g (act M p) 0) = determinant M * wedge p (hom f p 0)
  rw [h.boundary,act_wedge]

theorem angular_derivative (p v : Plane) :
    dang g (act M p) (act M v) = determinant M * dang f p v := by
  unfold dang
  rw [←act_add,←act_sub,h.angular,h.angular,h.angular]
  ring

theorem turn_root {p : Plane} (ha : ang f p = 0) :
    sq p * turn g (act M p) = sq (act M p) * turn f p := by
  have hp := polar g (act M p) (act M (perp p))
  rw [h.angular_derivative,dang_turn,h.angular,ha,mul_zero,mul_zero,zero_add,
    act_wedge,wedge_perp] at hp
  apply mul_left_cancel₀ h.nonsingular
  linarith only [hp]

theorem rad_root {p : Plane} (ha : ang f p = 0) :
    sq p * radial g (act M p,0) = sq (act M p) * radial f (p,0) := by
  have hp := congrArg (act M) (radial_root ha)
  rw [act_scale,act_scale,←h.boundary] at hp
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  change sq p * (hom g (act M p) 0).1 = radial f (p,0) * (act M p).1 at hx
  change sq p * (hom g (act M p) 0).2 = radial f (p,0) * (act M p).2 at hy
  change sq p * ((act M p).1 * (hom g (act M p) 0).1 + (act M p).2 * (hom g (act M p) 0).2) =
    ((act M p).1^2 + (act M p).2^2) * radial f (p,0)
  linear_combination (act M p).1 * hx + (act M p).2 * hy

theorem finite : badFinite f → badFinite g := by
  rintro ⟨p,hp,he⟩
  refine ⟨act M p + u, by rw [h.forward,hp,act_zero],?_⟩
  rwa [(h.eigenvalues p).1,(h.eigenvalues p).2]

theorem infinity : badInfinity f → badInfinity g := by
  rintro ⟨p,hp,ha,he⟩
  refine ⟨act M p,h.act_ne hp,by rw [h.angular,ha,mul_zero],?_⟩
  rcases he with he | he
  · exact Or.inl (by rw [h.boundary,he,act_zero])
  · right
    apply mul_left_cancel₀ (sq_pos hp).ne'
    rw [h.turn_root ha,he,mul_zero,mul_zero]

theorem positive_ratio {p : Plane} (hp : p ≠ 0) (ha : ang f p = 0)
    (hd : 0 < turn f p * radial f (p,0)) : 0 < turn g (act M p) * radial g (act M p,0) := by
  have he : sq p ^ 2 * (turn g (act M p) * radial g (act M p,0)) =
      sq (act M p)^2 * (turn f p * radial f (p,0)) := by
    rw [pow_two, mul_mul_mul_comm, h.turn_root ha, h.rad_root ha]
    ring
  have hx := mul_pos (pow_pos (sq_pos (h.act_ne hp)) 2) hd
  rw [←he] at hx
  exact pos_of_mul_pos_right hx (sq_nonneg _)

end Pushes
end Chambers.Affine

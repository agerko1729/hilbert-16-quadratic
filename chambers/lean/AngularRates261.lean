import Sense261

/-! Polar rates of the homogeneous angular polynomials. -/
noncomputable section
namespace Chambers.Sense
open Chambers.Affine
local notation "R" => Chambers.Affine.sq
variable {v w : Plane} {u h : ℝ → Plane} {s : ℝ} {f : Coeff} {p : Plane}

theorem split (hv : v ≠ 0) (w : Plane) :
    w = (Collar.dot v w/R v) • v + (wedge v w/R v) • perp v := by
  have hn := (sq_pos hv).ne'
  ext <;> simp [Collar.dot,wedge,perp] <;> field_simp <;> unfold Affine.sq <;> ring

private theorem din₁ (hu : HasDerivAt u v s) :
    HasDerivAt (fun t => (u t).1) v.1 s := by simpa using hu.hasFDerivAt.fst.hasDerivAt
private theorem din₂ (hu : HasDerivAt u v s) :
    HasDerivAt (fun t => (u t).2) v.2 s := by simpa using hu.hasFDerivAt.snd.hasDerivAt

theorem velocity (hu : HasDerivAt u v s) : HasDerivAt (L f p ∘ u) (L f p v) s := by
  let M := jac f p
  exact (((din₁ hu).const_mul M.1.1).add ((din₂ hu).const_mul M.2.1)).prodMk
    (((din₁ hu).const_mul M.1.2).add ((din₂ hu).const_mul M.2.2))

theorem quad_rate (hu : HasDerivAt u v s) : HasDerivAt (Q f ∘ u) (Q' f (u s) v) s := by
  have hx := din₁ hu
  have hy := din₂ hu
  have h (a b c : ℝ) : HasDerivAt (fun t => a*(u t).1^2+b*(u t).1*(u t).2+c*(u t).2^2)
      ((2*a*(u s).1+b*(u s).2)*v.1+(b*(u s).1+2*c*(u s).2)*v.2) s :=
    ((((hx.pow 2).const_mul a).add ((hx.const_mul b).mul hy)).add
      ((hy.pow 2).const_mul c)).congr_deriv (by simp; ring)
  have he := (h (f 3) (f 4) (f 5)).prodMk (h (f 9) (f 10) (f 11))
  simpa [Function.comp_def,Q,Q',hom,SaddleForm.matrix,act] using he

theorem bracket (hu : HasDerivAt u v s) (hw : HasDerivAt h w s) :
    HasDerivAt (fun t => wedge (u t) (h t)) (wedge v (h s)+wedge (u s) w) s :=
  (((din₁ hu).mul (din₂ hw)).sub ((din₂ hu).mul (din₁ hw))).congr_deriv (by unfold wedge; ring)

theorem rrule (hu : HasDerivAt u v s) :
    HasDerivAt (fun t => R (u t)) (2*Collar.dot (u s) v) s :=
  (((din₁ hu).pow 2).add ((din₂ hu).pow 2)).congr_deriv (by simp [Collar.dot]; ring)

theorem lin (f : Coeff) (p v : Plane) (a b : ℝ) :
    L f p (a • v+b • perp v) = a • L f p v+b • L f p (perp v) := by
  unfold L; rw [act_add,act_scale,act_scale]

theorem quad (f : Coeff) (v : Plane) (a b : ℝ) :
    Q' f v (a • v+b • perp v) = (2*a) • Q f v + b • Q' f v (perp v) := by
  ext <;> simp [Q',Q,SaddleForm.matrix,act,hom] <;> ring

variable {a b : ℝ} (hu : HasDerivAt u (a • u s + b • perp (u s)) s)
include hu

theorem krate :
    HasDerivAt (K f p ∘ u) (2*a*K f p (u s)+b*K' f p (u s)) s := by
  apply (bracket hu (velocity (f:=f) (p:=p) hu)).congr_deriv
  simp [K,K',lin,wedge]; ring

theorem arate : HasDerivAt (ang f ∘ u) (3*a*ang f (u s)+b*turn f (u s)) s := by
  apply (bracket hu (quad_rate (f:=f) hu)).congr_deriv
  rw [ang_eq,ang_turn,quad]
  simp [wedge]; ring

theorem drate :
    HasDerivAt (D f p ∘ u) (3*a*D f p (u s)+b*D' f p (u s)) s := by
  apply (bracket (velocity (f:=f) (p:=p) hu) (quad_rate (f:=f) hu)).congr_deriv
  rw [lin,quad]
  simp [D,D',wedge]; ring

theorem erate :
    HasDerivAt (E f p ∘ u) (8*a*E f p (u s)+b*E' f p (u s)) s := by
  apply ((((krate (f:=f) (p:=p) hu).neg).mul (arate (f:=f) hu)).mul
    (drate (f:=f) (p:=p) hu)).congr_deriv
  simp [E,E']; ring

theorem normalized (hn : u s ≠ 0) :
    HasDerivAt (normE f p ∘ u) (b*E' f p (u s)/(R (u s))^4) s := by
  have hr : HasDerivAt (fun t => R (u t)) (2*a*R (u s)) s :=
    (rrule hu).congr_deriv (by simp [Collar.dot,Affine.sq,perp]; ring)
  have hs := (sq_pos hn).ne'
  apply ((erate (f:=f) (p:=p) hu).div (hr.pow 4) (pow_ne_zero _ hs)).congr_deriv
  simp only [Function.comp_apply,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat]
  field_simp
  ring

end Chambers.Sense
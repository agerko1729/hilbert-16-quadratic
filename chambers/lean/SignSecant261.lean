import DulacBoundary261
import Spec261

/-! A simple arithmetic sufficient condition for the absence of
closed orbits and circuits at a secant weak focus. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Double
variable (a b c μ β : ℝ)

def normal : Plane := ((a-2*c)/β,μ/β)
def A := μ + μ*(a-2*c)/β
def B := μ^2 - (a-2*c)*a + (μ^2 - (a-2*c)^2)/β
def D := μ*c + b*(a-2*c) - μ*(a-2*c)/β

theorem identity (h : β ≠ 0) (z : Space) :
    Dulac.phi (secant a b c μ) β (normal a c μ β) z =
      Binary.quad (A a c μ β) (B a c μ β) (D a b c μ β) z.1.1 z.1.2 := by
  simp [Dulac.phi,Dulac.tau,Dulac.cut,Angle.along,secant,hom,normal,Binary.quad,A,B,D]
  field_simp
  ring

theorem negative {a b c : ℝ} (ha : a < 0) (hd : b^2 < 4*a*c) {p : Plane} (hp : p ≠ 0) :
    Binary.quad a b c p.1 p.2 < 0 := by
  by_cases h : p.2 = 0
  · have he : p.1 ≠ 0 := fun e => hp (Prod.ext e h)
    simpa [Binary.quad,h] using mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero he)
  have hh : 0 < 4*a * Binary.quad a b c p.1 p.2 := by
    unfold Binary.quad
    linarith only [sq_nonneg (2*a*p.1+b*p.2),
      mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero h)]
  exact neg_of_mul_pos_right hh (by linarith)

def certificate (h : β ≠ 0) (ha : A a c μ β < 0)
    (hd : (B a c μ β)^2 < 4*A a c μ β*D a b c μ β) : Dulac.Certificate (secant a b c μ) where
  beta := β
  v := normal a c μ β
  ne := h
  origin := (origin _ _ _ _).1
  sign z := by
    rw [identity _ _ _ _ _ h]
    rcases eq_or_ne z.1 0 with he|he
    · simp [Binary.quad,he]
    · exact (negative ha hd he).le
  strict z he := by rw [identity _ _ _ _ _ h]; exact negative ha hd he

def shear (a b c μ t : ℝ) : Coeff := ![0,0,1,0,-a,b,0,-1,t,1,μ-t*a,c+t*b]

theorem shear_zero : shear a b c μ 0 = secant a b c μ := by simp [shear,secant]
theorem continuous_shear : Continuous (shear a b c μ) := by
  apply continuous_pi; intro i; fin_cases i <;> simp [shear] <;> fun_prop

theorem shear_vel (t : ℝ) (u : Plane) : vel (shear a b c μ t) u =
    ((vel (secant a b c μ) u).1,(vel (secant a b c μ) u).2 + t*(vel (secant a b c μ) u).1) := by
  ext <;> simp [shear,secant,vel,hom]; ring

theorem shear_fixed (t : ℝ) (u : Plane) :
    vel (shear a b c μ t) u = 0 ↔ vel (secant a b c μ) u = 0 := by
  rw [shear_vel]
  constructor
  · intro h
    have h₁ : (vel (secant a b c μ) u).1 = 0 := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (by simpa [h₁] using h₂)
  · intro h; simp [h]

theorem shear_trace (t : ℝ) (u : Plane) :
    tr (shear a b c μ t) u = tr (secant a b c μ) u + t * (1-a*u.1+2*b*u.2) := by
  simp [shear,secant,tr]; ring

theorem shear_det (t : ℝ) (u : Plane) : det (shear a b c μ t) u = det (secant a b c μ) u := by
  simp [shear,secant,det]; ring

end Chambers.Double

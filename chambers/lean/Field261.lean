import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! All twelve affine coefficients vary independently. The ordering agrees
with integer-fields.tsv. On the sphere use coordinates ((x,y),w). -/
noncomputable section
namespace Chambers

abbrev Coeff := Fin 12 → ℝ
abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ

def hom (f : Coeff) (p : Plane) (w : ℝ) : Plane :=
  (f 0*w^2 + f 1*p.1*w + f 2*p.2*w + f 3*p.1^2 + f 4*p.1*p.2 + f 5*p.2^2,
   f 6*w^2 + f 7*p.1*w + f 8*p.2*w + f 9*p.1^2 + f 10*p.1*p.2 + f 11*p.2^2)

def vel (f : Coeff) (p : Plane) : Plane := hom f p 1

def tr (f : Coeff) (p : Plane) : ℝ :=
  (f 1 + 2*f 3*p.1 + f 4*p.2) + (f 8 + f 10*p.1 + 2*f 11*p.2)

def det (f : Coeff) (p : Plane) : ℝ :=
  (f 1 + 2*f 3*p.1 + f 4*p.2)*(f 8 + f 10*p.1 + 2*f 11*p.2) -
  (f 2 + f 4*p.1 + 2*f 5*p.2)*(f 7 + 2*f 9*p.1 + f 10*p.2)

def SimpleZeros (f : Coeff) : Prop := ∀ p, vel f p = 0 → det f p ≠ 0

def LeadingRegular (f : Coeff) : Prop := ∀ p : Plane, p ≠ 0 → hom f p 0 ≠ 0

def ang (f : Coeff) (p : Plane) : ℝ :=
  p.1*(hom f p 0).2 - p.2*(hom f p 0).1

def turn (f : Coeff) (p : Plane) : ℝ :=
  p.1*((f 10-f 3)*p.1^2 + 2*(f 11-f 4)*p.1*p.2 - 3*f 5*p.2^2) -
  p.2*(3*f 9*p.1^2 + 2*(f 10-f 3)*p.1*p.2 + (f 11-f 4)*p.2^2)

def radial (f : Coeff) (z : Space) : ℝ :=
  z.1.1*(hom f z.1 z.2).1 + z.1.2*(hom f z.1 z.2).2

def disk : Set Space := {z | z.1.1^2 + z.1.2^2 + z.2^2 = 1 ∧ 0 ≤ z.2}

def compact (f : Coeff) (z : Space) : Space :=
  (((hom f z.1 z.2).1 - radial f z*z.1.1,
    (hom f z.1 z.2).2 - radial f z*z.1.2), -radial f z*z.2)

def dot (u v : Space) : ℝ := u.1.1*v.1.1 + u.1.2*v.1.2 + u.2*v.2

theorem hom_scale (f : Coeff) (p : Plane) (w s : ℝ) :
    hom f (s*p.1, s*p.2) (s*w) =
      (s^2*(hom f p w).1, s^2*(hom f p w).2) := by
  apply Prod.ext <;> simp only [hom] <;> ring

theorem tangent_compact (f : Coeff) (z : Space) (hz : z ∈ disk) :
    dot z (compact f z) = 0 := by
  change z.1.1^2 + z.1.2^2 + z.2^2 = 1 ∧ 0 ≤ z.2 at hz
  have h := congrArg (fun t : ℝ => radial f z * t) hz.1
  unfold dot compact
  dsimp only
  unfold radial at h ⊢
  linarith only [h]

end Chambers

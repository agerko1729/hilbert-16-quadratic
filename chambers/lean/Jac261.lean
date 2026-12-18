import Field261

/-! The derivative of the compactified field and its action on the
tangent plane. Coordinates are taken in the ambient three-space. -/
noncomputable section
namespace Chambers.Lyap

def e₁ : Space := ((1,0),0)
def e₂ : Space := ((0,1),0)
def e₃ : Space := ((0,0),1)

def cross (a b : Space) : Space :=
  ((a.1.2*b.2-a.2*b.1.2, a.2*b.1.1-a.1.1*b.2), a.1.1*b.1.2-a.1.2*b.1.1)

def vol (a b c : Space) : ℝ := dot a (cross b c)

def homD (f : Coeff) (z u : Space) : Plane :=
  ((f 1*z.2 + 2*f 3*z.1.1 + f 4*z.1.2)*u.1.1 +
   (f 2*z.2 + f 4*z.1.1 + 2*f 5*z.1.2)*u.1.2 +
   (2*f 0*z.2 + f 1*z.1.1 + f 2*z.1.2)*u.2,
   (f 7*z.2 + 2*f 9*z.1.1 + f 10*z.1.2)*u.1.1 +
   (f 8*z.2 + f 10*z.1.1 + 2*f 11*z.1.2)*u.1.2 +
   (2*f 6*z.2 + f 7*z.1.1 + f 8*z.1.2)*u.2)

def radD (f : Coeff) (z u : Space) : ℝ :=
  u.1.1*(hom f z.1 z.2).1 + u.1.2*(hom f z.1 z.2).2 +
  z.1.1*(homD f z u).1 + z.1.2*(homD f z u).2

def compactD (f : Coeff) (z u : Space) : Space :=
  (homD f z u, 0) - radD f z u • z - radial f z • u

/-- Agree with the derivative on tangent vectors and send the normal to itself. -/
def jac (f : Coeff) (z u : Space) : Space :=
  compactD f z u + dot z u • (z - compactD f z z)

def jacDet (f : Coeff) (z : Space) : ℝ :=
  vol (jac f z e₁) (jac f z e₂) (jac f z e₃)

theorem jac_tangent (f : Coeff) (z u : Space) (h : dot z u = 0) :
    jac f z u = compactD f z u := by simp [jac,h]

theorem jac_normal (f : Coeff) (z : Space) (h : z ∈ disk) :
    jac f z z = z := by
  have h' : dot z z = 1 := by
    unfold dot
    simpa only [pow_two] using h.1
  simp [jac,h']

def combine (a b c x : Space) : Space := x.1.1 • a + x.1.2 • b + x.2 • c

set_option maxHeartbeats 1200000 in
theorem jac_columns (f : Coeff) (z u : Space) :
    jac f z u = combine (jac f z e₁) (jac f z e₂) (jac f z e₃) u := by
  unfold combine jac
  generalize z - compactD f z z = v
  ext <;> simp [dot,compactD,radD,homD,e₁,e₂,e₃] <;> ring

set_option maxHeartbeats 2400000 in
theorem vol_combine (a b c u v w : Space) :
    vol (combine a b c u) (combine a b c v) (combine a b c w) =
      vol a b c * vol u v w := by
  simp [vol,cross,dot,combine]
  ring

theorem vol_jac (f : Coeff) (z u v w : Space) :
    vol (jac f z u) (jac f z v) (jac f z w) =
      jacDet f z * vol u v w := by
  rw [jac_columns f z u, jac_columns f z v, jac_columns f z w]
  exact vol_combine _ _ _ _ _ _

end Chambers.Lyap

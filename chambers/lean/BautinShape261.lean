import BautinForm261

/-! Normalization of the third-order obstruction by the vector
sum of the two pure-square coefficients. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine (sq_pos act Matrix2)
open FourCycles.Focus.General (Quad wave slice D4 D6 D8 D4_slice D6_slice D8_slice phase multiplier)
open FourCycles.Focus.General (project twist nonharmonic septic_location)
variable {a x z : Plane} {C : Quad}

def normMatrix (x : Plane) : Matrix2 := ((x.1,x.2),(x.2,-x.1))
def m (x : Plane) := x.1^3-3*x.1*x.2^2
def n (x : Plane) := x.2^3-3*x.2*x.1^2
def u (a x : Plane) := ((4*a.1-6)*m x-4*a.2*n x)/Affine.sq x
def v (a x : Plane) := (-(4*a.1-6)*n x-4*a.2*m x)/Affine.sq x
def mode (a x : Plane) := slice (u a x) (v a x) x.1 x.2 5

def axis (C : Quad) : Plane := (C.p+C.r,C.u+C.w)
def a3 (C : Quad) := C.p-C.r-C.v
def b3 (C : Quad) := C.u-C.w+C.q
def tag (C : Quad) : Plane :=
  let x := axis C
  (3/2+(a3 C*m x-b3 C*n x)/(4*Affine.sq x^2),-(a3 C*n x+b3 C*m x)/(4*Affine.sq x^2))

theorem harmonic (x : Plane) : m x^2+n x^2 = Affine.sq x^3 := by unfold m n Affine.sq; ring

theorem mode_axis (a x : Plane) : axis (mode a x) = x := by
  ext <;> simp [axis,mode,slice]

theorem mode_harmonics (a x : Plane) : a3 (mode a x) = u a x ∧ b3 (mode a x) = v a x := by
  constructor <;> simp [a3,b3,mode,slice] <;> ring

theorem mode_tag (a : Plane) (hx : x ≠ 0) : tag (mode a x) = a := by
  have hp := (sq_pos hx).ne'
  simp only [tag,mode_axis,(mode_harmonics _ _).1,(mode_harmonics _ _).2,u,v]
  ext <;> dsimp only <;> field_simp <;> unfold m n Affine.sq <;> ring

theorem unpack (hc : C = project C 5) (hx : axis C ≠ 0) : mode (tag C) (axis C) = C := by
  have hp := (sq_pos hx).ne'
  have h₁ : u (tag C) (axis C) = a3 C := by
    unfold u tag; dsimp only
    field_simp; unfold m n Affine.sq; ring
  have h₂ : v (tag C) (axis C) = b3 C := by
    unfold v tag; dsimp only
    field_simp; unfold m n Affine.sq; ring
  rw [mode,h₁,h₂]
  exact hc.symm

theorem harmonic_ids (a : Plane) (hx : x ≠ 0) :
    phase (u a x) (v a x) x.1 x.2 = -4*a.2*Affine.sq x^2 ∧
    multiplier (u a x) (v a x) x.1 x.2 5 = 720*Affine.sq x*BautinBands.T a.1 a.2 := by
  have hn := (sq_pos hx).ne'
  constructor
  · unfold phase u v; field_simp; unfold m n Affine.sq; ring
  unfold multiplier u v BautinBands.T
  field_simp; unfold m n Affine.sq; ring

theorem orders (a : Plane) (hx : x ≠ 0) : D4 (mode a x) = 0 ∧ D6 (mode a x) = 0 ∧
    D8 (mode a x) = -25/64*(a.2*BautinBands.T a.1 a.2)*Affine.sq x^3 := by
  unfold mode
  rw [D4_slice,D6_slice,D8_slice,(harmonic_ids a hx).1,(harmonic_ids a hx).2]
  refine ⟨rfl,by ring,?_⟩
  ring

theorem locus (C : Quad) : (D4 C = 0 ∧ D6 C = 0 ∧ D8 C < 0) ↔
    axis C ≠ 0 ∧ mode (tag C) (axis C) = C ∧ 0 < (tag C).2*BautinBands.T (tag C).1 (tag C).2 := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have hx : axis C ≠ 0 := fun he => (nonharmonic (.inr h₃.ne)).elim
      (fun h => h (congrArg Prod.fst he)) (fun h => h (congrArg Prod.snd he))
    have he := unpack (septic_location h₁ h₂ h₃.ne).1 hx
    refine ⟨hx,he,?_⟩
    rw [←he,(orders _ hx).2.2] at h₃
    exact pos_of_mul_neg_right (neg_of_mul_neg_left h₃ (pow_pos (sq_pos hx) 3).le) (by norm_num)
  rintro ⟨hx,he,hp⟩
  obtain ⟨h₁,h₂,h₃⟩ := orders (tag C) hx
  rw [he] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃.trans_lt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp)
    (pow_pos (sq_pos hx) _))⟩

theorem normalization (a z : Plane) (hx : x ≠ 0) :
    act (normMatrix x) (wave (mode a x) z) = hom (F a) (act (normMatrix x) z) 0 := by
  have hp := (sq_pos hx).ne'
  ext <;> simp [act,normMatrix,wave,mode,slice,u,v,F,hom] <;> field_simp <;> unfold Affine.sq m n <;> ring

end Chambers.Bautin

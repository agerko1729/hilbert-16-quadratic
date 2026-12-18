import NodeThree261
import Normalize261

/-!
# Source at zero and saddle at (0,1)

In target coordinates given by the source matrix the only free
coefficients are the columns of x² and xy. The second nonzero
equilibrium is unique and a saddle if and only if the residual
binary quadratic W has negative sign everywhere.
-/
open Set
noncomputable section
namespace Chambers.Node.Pair
open Chambers.Affine

def axis : Plane := (0,1)
theorem axis_ne : axis ≠ 0 := by simp [axis]

def core (r : Matrix2) : Coeff := ![0,1,0,r.1.1,r.2.1,0,0,0,1,r.1.2,r.2.2,-1]
def make (A r : Matrix2) : Coeff := leftPair (core r) A

def W (r : Matrix2) (z : Plane) : ℝ :=
  r.1.2*z.1^2 + (r.2.2-r.1.1)*z.1*z.2 - (1+r.2.1)*z.2^2

def Shape (r : Matrix2) : Prop := ∀ z : Plane, z ≠ 0 → W r z < 0

theorem vel_core (r : Matrix2) (p : Plane) : vel (core r) p = p + hom (core r) p 0 := by
  ext <;> simp [core,vel,hom] <;> ring

theorem ang_core (r : Matrix2) (p : Plane) : ang (core r) p = p.1*W r p := by
  simp [ang,W,core,hom]; ring

theorem det_axis (A r : Matrix2) : det (make A r) axis = determinant A * (-(1+r.2.1)) := by
  rw [make,SaddleForm.det_left]
  congr 1
  simp [det,core,axis]
  ring

theorem jac_origin (A r : Matrix2) : jac (make A r) 0 = A := by
  apply act_ext
  intro v
  rw [central,make,SaddleForm.vel_left,SaddleForm.vel_left,←act_sub,←act_scale]
  congr 1
  ext <;> simp [core,vel,hom] <;> ring

theorem cont {X : Type*} [TopologicalSpace X] {A r : X → Matrix2}
    (hA : Continuous A) (hr : Continuous r) : Continuous (fun x => make (A x) (r x)) := by
  apply SaddleForm.left_cont _ hA
  apply continuous_pi
  intro i
  fin_cases i <;> simp [core] <;> fun_prop

theorem detD (A r : Matrix2) : det (make A r) 0 = determinant A := by
  rw [←determinant_jac,jac_origin]

theorem core_hom (r : Matrix2) (x y : ℝ) :
    hom (core r) (x,y) 0 = (r.1.1*x^2 + r.2.1*x*y, r.1.2*x^2 + r.2.2*x*y-y^2) := by
  simp [hom,core,sub_eq_add_neg]

theorem Shape.leading {r : Matrix2} (h : Shape r) : LeadingRegular (core r) := by
  rintro ⟨x,y⟩ hp he
  have ha : ang (core r) (x,y) = 0 := by simp [ang,he]
  rw [ang_core] at ha
  have hx : x = 0 := (mul_eq_zero.mp ha).resolve_right (h _ hp).ne
  have hh := congrArg Prod.snd he
  simp [core_hom,hx] at hh
  exact hp (by simp [hx,hh])

theorem Shape.roots {r : Matrix2} (h : Shape r) {p : Plane} (hp : vel (core r) p = 0) :
    p = 0 ∨ p = axis := by
  by_cases h₀ : p = 0
  · left; exact h₀
  right
  rcases p with ⟨x,y⟩
  rw [vel_core] at hp
  have he : hom (core r) (x,y) 0 = -(x,y) := eq_neg_of_add_eq_zero_right hp
  have ha : ang (core r) (x,y) = 0 := by simp [ang,he]; ring
  rw [ang_core] at ha
  have hx : x = 0 := (mul_eq_zero.mp ha).resolve_right (h _ h₀).ne
  have hh := congrArg Prod.snd he
  simp [core_hom,hx] at hh
  have hy : y ≠ 0 := by rintro rfl; exact h₀ (by simp [hx])
  have hj := (mul_eq_zero.mp (show y*(y-1) = 0 by nlinarith only [hh])).resolve_left hy
  exact Prod.ext hx (sub_eq_zero.mp hj)

theorem Shape.regular {r : Matrix2} (h : Shape r) {A : Matrix2} (hA : Nodal A) :
    LeadingRegular (make A r) := by
  intro p hp
  rw [make,SaddleForm.left_spec]
  exact SaddleForm.nonzero_act hA.1.ne' (h.leading p hp)

theorem zero_axis (A r : Matrix2) : vel (make A r) axis = 0 := by
  rw [make,SaddleForm.vel_left]
  simp [axis,vel,hom,core,act]

theorem Shape.only {r : Matrix2} (h : Shape r) {A : Matrix2} (hA : Nodal A)
    {p : Plane} (hp : vel (make A r) p = 0) (hn : p ≠ 0) : p = axis := by
  have he : vel (core r) p = 0 := by
    by_contra h'
    exact SaddleForm.nonzero_act hA.1.ne' h' (by rwa [make,SaddleForm.vel_left] at hp)
  exact (h.roots he).resolve_left hn

theorem Shape.node {r : Matrix2} (h : Shape r) {A : Matrix2} (hA : Nodal A) :
    At (make A r) 0 := by
  have he : Nodal (jac (make A r) 0) := by rw [jac_origin]; exact hA
  rw [Nodal,trace_jac,determinant_jac] at he
  refine ⟨?_,he.1,he.2.1,he.2.2,?_⟩
  · rw [make,SaddleForm.vel_left]; simp [vel,hom,core,act]
  · intro p hp hn
    rw [h.only hA hp hn,det_axis]
    apply mul_neg_of_pos_of_neg hA.1
    simpa [axis,W] using h axis axis_ne

theorem Shape.tag {r : Matrix2} (h : Shape r) {A : Matrix2} (hA : Nodal A) :
    leadingTag (make A r) = 0 := by
  have hp := h.node hA
  have hc := hp.count (h.regular hA)
  have hs : Zeros.saddles (make A r) = {axis} := by
    rw [hp.saddles]
    ext q
    change (vel (make A r) q = 0 ∧ q ≠ 0) ↔ q = axis
    exact ⟨fun hh => h.only hA hh.1 hh.2,fun he => he.symm ▸ ⟨zero_axis _ _,axis_ne⟩⟩
  rw [hs,ncard_singleton] at hc
  omega

theorem Shape.one {r : Matrix2} (h : Shape r) {A : Matrix2} (hA : Nodal A)
    (hd : delta (make A r) < 0) : make A r ∈ Locus 0 1 :=
  ⟨infinity_regular (h.regular hA) hd.ne,h.tag hA,ite_eq_right hd.not_gt,0,h.node hA⟩

theorem Shape.three {r : Matrix2} (h : Shape r) {A : Matrix2} (hA : Nodal A)
    (hd : 0 < delta (make A r)) : make A r ∈ Locus 0 3 :=
  ⟨infinity_regular (h.regular hA) hd.ne',h.tag hA,ite_eq_left hd,0,h.node hA⟩

def Test (r : Matrix2) : Prop :=
  0 < 1+r.2.1 ∧ (r.2.2 - r.1.1)^2 < -4*r.1.2*(1+r.2.1)

theorem Test.shape {r : Matrix2} (h : Test r) : Shape r := by
  rintro ⟨x,y⟩ hp
  by_cases hx : x=0
  · have hy : y ≠ 0 := by rintro rfl; exact hp (by simp [hx])
    simpa [W,hx] using neg_neg_of_pos (mul_pos h.1 (sq_pos_of_ne_zero hy))
  have ht := mul_lt_mul_of_pos_right h.2 (sq_pos_of_ne_zero hx)
  have hs := sq_nonneg ((r.2.2-r.1.1)*x - 2*(1+r.2.1)*y)
  by_contra! he
  have hh := mul_nonneg h.1.le he
  unfold W at hh
  nlinarith only [ht,hs,hh]

theorem Shape.test {r : Matrix2} (h : Shape r) : Test r := by
  have hp : 0 < 1+r.2.1 := by
    have hh := h axis axis_ne
    simp [W,axis] at hh
    linarith
  have hh := h (2*(1+r.2.1),r.2.2-r.1.1) (by
    intro he
    have ht := congrArg Prod.fst he
    change 2*(1+r.2.1) = 0 at ht
    linarith)
  unfold W at hh
  refine ⟨hp,?_⟩
  by_contra! he
  have hz := mul_le_mul_of_nonneg_left he hp.le
  nlinarith only [hh,hz]

end Chambers.Node.Pair

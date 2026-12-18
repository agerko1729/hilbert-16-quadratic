import NodeRising261

/-!
# A coordinate patch for a boundary saddle

The affine saddle is vertical. The distinguished angular root is
horizontal. Fixing its radial sign, the remaining inequalities have
convex parameter domains after subtracting two lower bounds.
-/
open Set
noncomputable section
namespace Chambers.Node.Pair
open Chambers.Affine

theorem lead3 (A r : Matrix2) :
    make A r 3 = A.1.1*r.1.1 + A.2.1*r.1.2 := by
  simp [make,leftPair,recover,pairH,act,core_hom]

theorem lead9 (A r : Matrix2) :
    make A r 9 = A.1.2*r.1.1 + A.2.2*r.1.2 := by
  simp [make,leftPair,recover,pairH,act,core_hom]

theorem lead10 (A r : Matrix2) :
    make A r 10 = A.1.2*r.2.1 + A.2.2*r.2.2 := by
  simp [make,leftPair,recover,pairH,act,core_hom]
  ring

theorem lead4 (A r : Matrix2) :
    make A r 4 = A.1.1*r.2.1 + A.2.1*r.2.2 := by
  simp [make,leftPair,recover,pairH,act,core_hom]
  ring

theorem lead5 (A r : Matrix2) : make A r 5 = -A.2.1 := by
  simp [make,leftPair,recover,pairH,act,core_hom]

theorem lead11 (A r : Matrix2) : make A r 11 = -A.2.2 := by
  simp [make,leftPair,recover,pairH,act,core_hom]

namespace Patch

def limit₁ (u v h : ℝ) := (h-u)^2/(-4*v)-1
def limit₂ (a c y h : ℝ) := (a-y*h)/c

theorem eqv_shape {u v h g : ℝ} (hv : v < 0) :
    Shape ((u,v),(g,h)) ↔ limit₁ u v h < g := by
  have ht : 0 < -4*v := by linarith only [hv]
  unfold limit₁
  rw [sub_lt_iff_lt_add,div_lt_iff₀ ht]
  constructor
  · intro hs
    have hb := hs.test.2
    nlinarith only [hb]
  · intro hs
    apply Test.shape
    have hb : 0 < (g+1)*(-4*v) := lt_of_le_of_lt (sq_nonneg _) hs
    exact ⟨by linarith only [pos_of_mul_pos_left hb ht.le],by nlinarith only [hs]⟩

theorem eqv_rising {A r : Matrix2} {a : ℝ} (ha : 0 < a*A.1.2)
    (h3 : make A r 3 = a) (h9 : make A r 9 = 0) :
    Rising (make A r) (1,0) ↔ limit₂ a A.1.2 A.2.2 r.2.2 < r.2.1 := by
  have hc : A.1.2 ≠ 0 := right_ne_zero_of_mul ha.ne'
  have he : (A.1.2 * r.2.1 + A.2.2 * r.2.2 - a)*a =
      (a*A.1.2)*(r.2.1-limit₂ a A.1.2 A.2.2 r.2.2) := by
    unfold limit₂
    field_simp
    ring
  rw [horizontal_rising,kappa,h3,lead10,he]
  exact ⟨fun h => sub_pos.mp (pos_of_mul_pos_right h.2 ha.le),
    fun h => ⟨h9,mul_pos ha (sub_pos.mpr h)⟩⟩

abbrev Chart := Fin 7 → ℝ

/-- Off-diagonal coefficient, trace, normalized determinant, top
left coefficient, radial coefficient, lower mixed term and excess. -/
def domain (k : ℝ) : Set Chart :=
  {w | 0 < k*w 0 ∧ 0 < w 1 ∧ 0 < w 2 ∧ 4*w 2 ≤ 1 ∧ 0 < k*w 4 ∧ 0 < w 6}

def D (w : Chart) := w 2 * (w 1)^2
def y (w : Chart) := w 1 - w 3
def mat (w : Chart) : Matrix2 := ((w 3,w 0),((w 3*y w-D w)/w 0,y w))
def u (w : Chart) := w 4*y w/D w
def v (w : Chart) := -(w 4*w 0)/D w
def bottom (w : Chart) :=
  max (limit₁ (u w) (v w) (w 5)) (limit₂ (w 4) (w 0) (y w) (w 5))
def roots (w : Chart) : Matrix2 := ((u w,v w),(bottom w+w 6,w 5))
def encode (w : Chart) : Coeff := make (mat w) (roots w)

theorem sign_cross {k a c : ℝ} (ha : 0 < k*a) (hc : 0 < k*c) :
    0 < a*c :=
  pos_of_mul_pos_right (show 0 < k^2*(a*c) by nlinarith only [mul_pos ha hc]) (sq_nonneg k)

theorem D_pos {k : ℝ} {w : Chart} (hw : w ∈ domain k) : 0 < D w :=
  mul_pos hw.2.2.1 (sq_pos_of_pos hw.2.1)

theorem neg_v {k : ℝ} {w : Chart} (hw : w ∈ domain k) : v w < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos (sign_cross hw.2.2.2.2.1 hw.1)) (D_pos hw)

theorem nodal {k : ℝ} {w : Chart} (hw : w ∈ domain k) : Nodal (mat w) := by
  have hc : w 0 ≠ 0 := right_ne_zero_of_mul hw.1.ne'
  have hd : determinant (mat w) = D w := by
    unfold determinant wedge mat
    field_simp
    ring
  have ht : trace (mat w) = w 1 := by unfold trace mat y; ring
  rw [Nodal,hd,ht]
  refine ⟨D_pos hw,hw.2.1,?_⟩
  unfold D
  nlinarith only [mul_le_mul_of_nonneg_right hw.2.2.2.1 (sq_nonneg (w 1))]

theorem build {k : ℝ} {w : Chart} (hw : w ∈ domain k) : encode w ∈ Locus 0 3 := by
  have hc : w 0 ≠ 0 := right_ne_zero_of_mul hw.1.ne'
  have hd : D w ≠ 0 := (D_pos hw).ne'
  have h₃ : make (mat w) (roots w) 3 = w 4 := by
    rw [lead3]
    unfold mat roots u v
    field_simp
    ring
  have h₉ : make (mat w) (roots w) 9 = 0 := by
    rw [lead9]
    unfold mat roots u v
    ring
  have he : bottom w < bottom w+w 6 := lt_add_of_pos_right _ hw.2.2.2.2.2
  have h₁ : Shape (roots w) :=
    (eqv_shape (neg_v hw)).mpr ((le_max_left _ _).trans_lt he)
  have h₂ : Rising (make (mat w) (roots w)) (1,0) :=
    (eqv_rising (sign_cross hw.2.2.2.2.1 hw.1) h₃ h₉).mpr ((le_max_right _ _).trans_lt he)
  have hn := nodal hw
  exact h₁.three hn (rising_delta h₂ (h₁.regular hn) (h₁.tag hn))

end Patch
end Chambers.Node.Pair

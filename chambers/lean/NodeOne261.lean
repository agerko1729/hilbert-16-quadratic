import NodeFrame261
import NodeFactor261

/-!
# One finite saddle and one real direction at infinity

Linear interpolation preserves the definite quadratic factor of the
angular cubic and the negative definiteness of the separate form W.
This avoids any rotation of the source matrix.
-/
open Set
noncomputable section
namespace Chambers.Node.Pair
open Chambers.Affine

def atom (a b : ℝ) : Matrix2 := ((0,-a),(0,-b))
theorem atom_shape {a b : ℝ} (hab : b^2 < 4*a) : Shape (atom a b) := by
  apply Test.shape
  unfold Test atom
  simp
  exact hab

theorem ang_make (A r : Matrix2) (x y : ℝ) :
    ang (make A r) (x,y) = wedge (x,y) (act A (hom (core r) (x,y) 0)) := by
  unfold ang make
  rw [SaddleForm.left_spec]
  rfl

theorem atom_factor (A : Matrix2) (a b : ℝ) : Factored (make A (atom a b)) a b := by
  refine ⟨-A.2.2,A.2.1,?_⟩
  rintro ⟨x,y⟩
  rw [ang_make,core_hom]
  unfold atom wedge act Q
  ring

theorem atom_one {A : Matrix2} (hA : Nodal A) {a b : ℝ} (hab : b^2 < 4*a) :
    make A (atom a b) ∈ Locus 0 1 :=
  (atom_shape hab).one hA
    (factored_delta (atom_factor _ _ _) hab ((atom_shape hab).regular hA))

def blend (s r : Matrix2) (t : ℝ) := (1-t) • s + t • r

theorem Shape.blend {s r : Matrix2} (hs : Shape s) (hr : Shape r) {t : ℝ}
    (ht : t ∈ Icc 0 1) : Shape (blend s r t) := by
  intro p hp
  have he : W (Pair.blend s r t) p = (1-t)*W s p + t*W r p := by
    simp [W,Pair.blend]; ring
  rw [he]
  rcases eq_or_lt_of_le ht.1 with hz|hz
  · simpa [←hz] using hs p hp
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (hs p hp).le)
    (mul_neg_of_pos_of_neg hz (hr p hp))

theorem blend_factor {A s r : Matrix2} {a b : ℝ}
    (hs : Factored (make A s) a b) (hr : Factored (make A r) a b) (t : ℝ) :
    Factored (make A (blend s r t)) a b := by
  obtain ⟨u,v,h₁⟩ := hs
  obtain ⟨w,z,h₂⟩ := hr
  refine ⟨(1-t)*u+t*w,(1-t)*v+t*z,?_⟩
  rintro ⟨x,y⟩
  have he : ang (make A (blend s r t)) (x,y) =
      (1-t)*ang (make A s) (x,y) + t*ang (make A r) (x,y) := by
    simp [ang_make,core_hom,wedge,act,blend]
    ring
  rw [he,h₁,h₂]
  ring

private theorem same_factor {A s r : Matrix2} (hA : Nodal A)
    (hs : Shape s) (hr : Shape r) {a b : ℝ} (hq : b^2 < 4*a)
    (h₁ : Factored (make A s) a b) (h₂ : Factored (make A r) a b) :
    JoinedIn (Locus 0 1) (make A s) (make A r) := by
  let F := fun t : ℝ => make A (blend s r t)
  have hF : Continuous F := cont continuous_const (by unfold blend; fun_prop)
  apply JoinedIn.ofLine hF.continuousOn (by simp [F,blend]) (by simp [F,blend])
  rintro _ ⟨t,ht,rfl⟩
  have he := hs.blend hr ht
  exact he.one hA (factored_delta (blend_factor h₁ h₂ t) hq (he.regular hA))

def seed := make Id2 (atom 1 0)

theorem atom_joined {A : Matrix2} (hA : Nodal A) {a b : ℝ} (hab : b^2 < 4*a) :
    JoinedIn (Locus 0 1) seed (make A (atom a b)) := by
  let F := fun t : ℝ => make (mix A t) (atom (1-t+t*a) (t*b))
  have hF : Continuous F := cont (by unfold mix; fun_prop) (by unfold atom; fun_prop)
  apply JoinedIn.ofLine hF.continuousOn (by simp [F,mix,seed]) (by simp [F,mix])
  rintro _ ⟨t,ht,rfl⟩
  apply atom_one (hA.mix ht)
  rcases eq_or_lt_of_le ht.1 with hz|hz
  · norm_num [←hz]
  have hh : t^2 ≤ t := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg b),
    mul_lt_mul_of_pos_left hab hz,ht.2]

theorem joined_one {f : Coeff} (h : f ∈ Locus 0 1) : JoinedIn (Locus 0 1) seed f := by
  obtain ⟨A,r,hA,hr,hj⟩ := normalize h
  have h₁ := hj.target_mem.2.2.1
  have h₀ := ((infinity_regular_iff _).mp hj.target_mem.1).2
  have hd : delta (make A r) < 0 := by
    rcases lt_or_gt_of_ne h₀ with hδ|hδ
    · exact hδ
    · have he : angularTag (make A r) = 3 := ite_eq_left hδ
      omega
  obtain ⟨a,b,hd,hf⟩ := has_Q hd
  have hm := same_factor hA (atom_shape hd) hr hd (atom_factor A a b) hf
  exact ((atom_joined hA hd).trans hm).trans hj.symm

end Chambers.Node.Pair

namespace Chambers.Node

theorem one_direction : IsPathConnected (Locus 0 1) :=
  ⟨Pair.seed,Pair.atom_one Nodal.id (by norm_num),fun _ hf => Pair.joined_one hf⟩

end Chambers.Node

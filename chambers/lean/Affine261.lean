import Problem261
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Real affine changes of frame on all twelve coefficients. Matrices
are represented by their two columns. -/
open Set Function
noncomputable section
namespace Chambers.Affine

abbrev Matrix2 := Plane × Plane

def act (M : Matrix2) (p : Plane) : Plane :=
  (M.1.1 * p.1 + M.2.1 * p.2, M.1.2 * p.1 + M.2.2 * p.2)
def wedge (u v : Plane) := u.1*v.2-u.2*v.1
def determinant (M : Matrix2) := wedge M.1 M.2
def compose (M N : Matrix2) : Matrix2 := (act M N.1,act M N.2)
def trace (M : Matrix2) := M.1.1 + M.2.2
def adj (M : Matrix2) : Matrix2 := ((M.2.2,-M.1.2),(-M.2.1,M.1.1))
def inv (M : Matrix2) := (determinant M)⁻¹ • adj M
def Id2 : Matrix2 := ((1,0),(0,1))

variable (M N : Matrix2) (p q : Plane)

theorem act_wedge : wedge (act M p) (act M q) = determinant M * wedge p q := by
  unfold determinant wedge act
  ring

theorem det_comp : determinant (compose M N) = determinant M * determinant N :=
  act_wedge M N.1 N.2

theorem act_comp : act (compose M N) p = act M (act N p) := by
  ext <;> simp [compose,act] <;> ring

theorem act_id : act Id2 p = p := by simp [act,Id2]
theorem act_zero : act M 0 = 0 := by ext <;> simp [act]
theorem act_scale (s : ℝ) : act M (s • p) = s • act M p := by
  ext <;> simp [act] <;> ring
theorem act_add : act M (p+q) = act M p + act M q := by
  ext <;> simp [act] <;> ring
theorem act_neg : act M (-p) = -act M p := by
  ext <;> simp [act,add_comm]

theorem inv_comp (hm : determinant M ≠ 0) : compose (inv M) M = Id2 := by
  ext <;> simp [inv,compose,act,Id2,adj] <;> field_simp <;> simp [determinant,wedge] <;> ring
theorem comp_inv (hm : determinant M ≠ 0) : compose M (inv M) = Id2 := by
  ext <;> simp [inv,compose,act,Id2,adj] <;> field_simp <;> simp [determinant,wedge] <;> ring
theorem inv_nondegenerate (hm : determinant M ≠ 0) : determinant (inv M) ≠ 0 := by
  have he := det_comp M (inv M)
  rw [comp_inv M hm] at he
  intro h
  rw [h, mul_zero] at he
  norm_num [Id2,determinant,wedge] at he

theorem inv_act (hm : determinant M ≠ 0) : act (inv M) (act M p) = p := by
  rw [←act_comp,inv_comp M hm,act_id]
theorem act_inv (hm : determinant M ≠ 0) : act M (act (inv M) p) = p := by
  rw [←act_comp,comp_inv M hm,act_id]

theorem trace_comm : trace (compose M N) = trace (compose N M) := by
  unfold trace compose act
  ring
theorem associate (P : Matrix2) : compose (compose M N) P = compose M (compose N P) := by
  apply Prod.ext <;> exact act_comp _ _ _
theorem id_comp : compose Id2 M = M := by simp [compose,act_id]
theorem comp_id : compose M Id2 = M := by simp [compose,Id2,act]

theorem conjugate (P : Matrix2) (hm : determinant M ≠ 0)
    (h : compose N M = compose M P) : trace N = trace P ∧ determinant N = determinant P := by
  constructor
  · calc
      trace N = trace (compose (compose N M) (inv M)) := by rw [associate,comp_inv M hm,comp_id]
      _ = trace (compose (inv M) (compose M P)) := by rw [h,trace_comm]
      _ = trace P := by rw [←associate,inv_comp M hm,id_comp]
  · apply mul_left_cancel₀ hm
    rw [mul_comm (determinant M),←det_comp,h,det_comp]

/-- The translation column multiplies the homogeneous coordinate w. -/
def extFrame (u : Plane) : Space →L[ℝ] Space where
  toFun z := (act M z.1 + z.2 • u, z.2)
  map_add' a b := by ext <;> simp [act] <;> ring
  map_smul' r z := by ext <;> simp [act] <;> ring
  cont := by unfold act; fun_prop

theorem ext_apply (u : Plane) (z : Space) :
    extFrame M u z = (act M z.1 + z.2 • u,z.2) := rfl

theorem ext_left (u : Plane) (hm : determinant M ≠ 0) :
    LeftInverse (extFrame (inv M) (-act (inv M) u)) (extFrame M u) := by
  intro z
  simp [ext_apply,act_add,act_scale,inv_act _ _ hm]

theorem ext_right (u : Plane) (hm : determinant M ≠ 0) :
    RightInverse (extFrame (inv M) (-act (inv M) u)) (extFrame M u) := by
  intro z
  simp [ext_apply,act_add,act_scale,act_neg,act_inv _ _ hm]

/-- Polarize a homogeneous polynomial pair by evaluation at the
three coordinate axes and their three pairwise sums. -/
def recover (F : Space → Plane) : Coeff :=
  let u := F ((0,0),1)
  let v := F ((1,0),0)
  let w := F ((0,1),0)
  let a := F ((1,0),1) - v - u
  let b := F ((0,1),1) - w - u
  let c := F ((1,1),0) - v - w
  ![u.1,a.1,b.1,v.1,c.1,w.1,u.2,a.2,b.2,v.2,c.2,w.2]

def pairH (f : Coeff) (z : Space) := hom f z.1 z.2

theorem recover_inverse (f : Coeff) : recover (pairH f) = f := by
  funext i
  fin_cases i <;> simp [recover, pairH,hom] <;> ring

theorem pair_inj : Injective pairH := LeftInverse.injective recover_inverse

def rightPair (f : Coeff) (N : Matrix2) (u : Plane) : Coeff :=
  recover (pairH f ∘ extFrame N u)
def leftPair (f : Coeff) (M : Matrix2) : Coeff := recover (act M ∘ pairH f)

set_option maxHeartbeats 1600000 in
theorem rightPair_spec (f : Coeff) (N : Matrix2) (u : Plane) (z : Space) :
    pairH (rightPair f N u) z = pairH f (extFrame N u z) := by
  ext <;> simp [pairH,hom,rightPair,recover,ext_apply,act] <;> ring

set_option maxHeartbeats 800000 in
theorem leftPair_spec (f : Coeff) (M : Matrix2) (z : Space) :
    pairH (leftPair f M) z = act M (pairH f z) := by
  ext <;> simp [pairH,hom,leftPair,recover,act] <;> ring

def change (M : Matrix2) (u : Plane) (f : Coeff) : Coeff :=
  leftPair (rightPair f (inv M) (-act (inv M) u)) M

structure Pushes (M : Matrix2) (u : Plane) (f g : Coeff) : Prop where
  nonsingular : determinant M ≠ 0
  action : ∀ z, pairH g (extFrame M u z) = act M (pairH f z)

theorem change_spec (u : Plane) (f : Coeff) (hm : determinant M ≠ 0) :
    Pushes M u f (change M u f) := by
  refine ⟨hm,fun z => ?_⟩
  rw [change,leftPair_spec,rightPair_spec,ext_left M u hm z]

variable {M N} {f g h : Coeff} {u : Plane}

theorem Pushes.unique (h₁ : Pushes M u f g) (h₂ : Pushes M u f h) : g = h := by
  apply pair_inj
  funext z
  obtain ⟨z,rfl⟩ := (ext_right M u h₁.nonsingular).surjective z
  exact (h₁.action z).trans (h₂.action z).symm

theorem Pushes.inverse (h : Pushes M u f g) :
    Pushes (inv M) (-act (inv M) u) g f := by
  refine ⟨inv_nondegenerate M h.nonsingular,?_⟩
  intro z
  obtain ⟨z,rfl⟩ := (ext_right M u h.nonsingular).surjective z
  rw [ext_left M u h.nonsingular z,h.action,inv_act _ _ h.nonsingular]

theorem change_inverse (f : Coeff) (hm : determinant M ≠ 0) :
    change (inv M) (-act (inv M) u) (change M u f) = f := by
  exact (change_spec _ _ _ (inv_nondegenerate M hm)).unique (change_spec M u f hm).inverse

theorem change_id (f : Coeff) : change Id2 0 f = f := by
  have hm : determinant Id2 ≠ 0 := by norm_num [determinant,Id2,wedge]
  exact (change_spec Id2 0 f hm).unique ⟨hm,fun _ => by simp [ext_apply,act_id]⟩

end Chambers.Affine

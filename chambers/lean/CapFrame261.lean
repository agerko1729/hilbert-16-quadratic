import CapExclude261
import PivotCases261

/-! Move the invariant line of an antipodal circuit to a horizontal
line above the counterclockwise focus. -/
open Set Filter Function
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {p a v : Plane} {N : Network g}

structure Bar (g : Coeff) (p a v : Plane) : Prop where
  unit : Affine.sq v = 1
  off : wedge v (a-p) ≠ 0
  radial : ang g v = 0
  saddle : 0 < Chambers.turn g v*Chambers.radial g (v,0)
  wall : ∀ t : ℝ, wedge v (vel g (a+t • v)) = 0
  moving : ∀ t : ℝ, vel g (a+t • v) ≠ 0

theorem bar_of_poles {q : Plane} (h : N.Antipodal p q a v) : Bar g p a v := by
  have hu := left_ne_zero_of_mul h.separates.ne
  have hw := right_ne_zero_of_mul h.separates.ne
  have hloc : (v,0) ∈ N.knots := by rw [h.ends]; simp
  have hd := (Equator.data (N.isSaddle hloc)).2.2.2
  refine ⟨h.unit,?_,h.radial,hd,h.invariant,?_⟩
  · rw [show wedge v (a-p) = -wedge v (p-a) by simp [wedge]; ring]
    exact neg_ne_zero.mpr hu
  intro t he
  change a+t • v ∈ zeros g at he
  rw [h.pair] at he
  have hs : wedge v (a+t • v-a) = 0 := by simp [wedge]; ring
  rcases he with he|he
  · exact hu (he ▸ hs)
  exact hw ((mem_singleton_iff.mp he) ▸ hs)

namespace Bar

theorem neg (h : Bar g p a v) : Bar (-g) p a v := by
  refine ⟨h.unit,h.off,?_,?_,?_,?_⟩
  · rw [←neg_one_smul ℝ g,smul_ang,h.radial,mul_zero]
  · rw [←neg_one_smul ℝ g,smul_turn,smul_radial,neg_one_mul,neg_one_mul,neg_mul_neg]
    exact h.saddle
  · intro t
    rw [Node.neg_vel,show ∀ w : Plane, wedge v (-w) = -(wedge v w) by intro w; simp [wedge]; ring,
      h.wall,neg_zero]
  intro t
  rw [Node.neg_vel]
  exact neg_ne_zero.mpr (h.moving _)

def matrix (g : Coeff) (p a v : Plane) : Matrix2 :=
  let e := wedge v (a-p)
  let r := e*(jac g p).1.2
  ((r*v.1,-e*v.2),(r*v.2,e*v.1))

theorem det_matrix (h : Bar g p a v) :
    determinant (matrix g p a v) = wedge v (a-p)^2*(jac g p).1.2 := by
  have he : determinant (matrix g p a v) = wedge v (a-p)^2*(jac g p).1.2*Affine.sq v := by
    unfold matrix determinant wedge Affine.sq
    ring
  rw [he,h.unit,mul_one]

theorem direct (h : Bar g p a v) (ha : Node.Focus (jac g p)) :
    0 < determinant (matrix g p a v)*(jac g p).1.2 := by
  rw [h.det_matrix,mul_assoc]
  exact mul_pos (sq_pos_of_ne_zero h.off) (mul_self_pos.mpr (left_ne_zero_of_mul ha.offdiag.ne))

theorem make (h : Bar g p a v) (ha : Node.Focus (jac g p)) (hp : vel g p = 0) (hu : UniqueLine g)
    {G : Coeff} (hm : Pushes (matrix g p a v) (-act (matrix g p a v) p) g G) :
    Cap G (wedge v (a-p)^2) := by
  let M := matrix g p a v
  let u := -act M p
  change Pushes M u g G at hm
  let e := wedge v (a-p)
  let r := e*(jac g p).1.2
  have hr : r ≠ 0 := mul_ne_zero h.off (left_ne_zero_of_mul ha.offdiag.ne)
  have hv : v ≠ 0 := by intro he; have hu := h.unit; simp [he,Affine.sq] at hu
  have hY (w : Plane) : (act M w).2 = e*wedge v w := by simp [M,matrix,act,e,wedge]; ring
  have hx : act M v = (r,0) := by
    have he : act M v = (r*Affine.sq v,0) := by
      ext <;> simp [M,matrix,act,r,e,Affine.sq] <;> ring
    rw [he,h.unit,mul_one]
  have hrad := hm.angular v
  rw [hx,h.radial,mul_zero] at hrad
  have hh : G 9 = 0 := by simpa [ang,hom,hr] using hrad
  have ht := hm.positive_ratio hv h.radial h.saddle
  rw [hx] at ht
  have hs : 0 < G 3*(G 10-G 3) := by
    have he : Chambers.turn G (r,0)*Chambers.radial G ((r,0),0) = (r^3)^2*(G 3*(G 10-G 3)) := by
      simp [Chambers.turn,Chambers.radial,hom]; ring
    rw [he] at ht
    exact pos_of_mul_pos_right ht (sq_nonneg _)
  have hwall (x : ℝ) : ∃ t : ℝ, act M (a+t • v)+u = (x,e^2) := by
    let t := (x-(act M (a-p)).1)/r
    refine ⟨t,?_⟩
    rw [act_add,act_scale,hx,show act M a+t • (r,0)+u = act M (a-p)+t • (r,0)
      by rw [act_sub]; unfold u; abel]
    apply Prod.ext
    · change (act M (a-p)).1+t*r = x
      rw [show t*r = x-(act M (a-p)).1 from div_mul_cancel₀ _ hr]
      ring
    change (act M (a-p)).2+t*0 = e^2
    rw [hY]
    change e*e+t*0 = e^2
    ring
  apply Cap.of_saddle (rotor_push hp ha hm (add_neg_cancel _) (h.direct ha)) (sq_pos_of_ne_zero h.off)
    (hu.push hm) hh hs
  · intro x
    obtain ⟨t,ht⟩ := hwall x
    rw [←ht,hm.forward,hY,h.wall,mul_zero]
  intro x
  obtain ⟨t,ht⟩ := hwall x
  rw [←ht,hm.forward]
  exact hm.act_ne (h.moving _)

end Bar
end Chambers.Wheel

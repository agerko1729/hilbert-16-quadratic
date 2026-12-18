import Horizon261

/-! Invariant lines lifted to the compactification. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Network
open Chambers.Affine

def line (p v : Plane) (q : Space) := wedge v (q.1-q.2 • p)
def Free (f : Coeff) (p v : Plane) : Prop :=
  ∀ a, vel f a = 0 → det f a < 0 → wedge v (a-p) ≠ 0

theorem finite_line (p v : Plane) {q : Space} (h : q.2 ≠ 0) :
    line p v q = q.2*wedge v (affine q-p) := by
  simp [line,affine,wedge]
  field_simp

theorem invariant_cut {f : Coeff} (N : Network f) {p v : Plane}
    (hp : vel f p = 0) (hd : 0 < det f p) (hv : v ≠ 0)
    (he : ∀ t : ℝ, wedge v (vel f (p+t • v)) = 0) (hs : Free f p v) :
    N.Sided (line p v) := by
  let M : Matrix2 := ((v.1,-v.2),(v.2,v.1))
  have hm : determinant M = Affine.sq v := by simp [M,determinant,wedge,Affine.sq]; ring
  have hh := (sq_pos hv).ne'
  let u := -act M p
  let k := change M u f
  have ht : Pushes M u f k := change_spec _ _ _ (hm.trans_ne hh)
  have hx : act M p + u = 0 := add_neg_cancel _
  have ha : vel k 0 = 0 := by simpa [hx,hp,act_zero] using ht.forward p
  have hb : 0 < det k 0 := by rw [←hx,(ht.eigenvalues _).2]; exact hd
  have hy (q : Plane) : (act M q).2 = wedge v q := by simp [act,M,wedge]; ring
  have hk (s : ℝ) : (vel k (s,0)).2 = 0 := by
    let t := s / Affine.sq v
    have hw : act M v = (Affine.sq v,0) := by ext <;> simp [act,M,Affine.sq] <;> ring
    have hi : act M (p+t • v)+u = (s,0) := by
      rw [act_add,act_scale,hw]
      ext <;> simp [u,t,hh]
    rw [←hi,ht.forward,hy,he]
  have he₁ := hk 1
  have he₂ := hk (-1)
  simp [vel,hom,(Chart.constants ha).2] at he₁ he₂
  have hw (q : Space) : (high M u q).2 = line p v q := by
    simp [high,u,act,M,line,wedge]; ring
  have hu (q : Space) (hq : q ∈ N.knots) (hl : (high M u q).2 = 0) : q.2 = 0 := by
    by_contra he
    have hv := N.isSaddle hq
    have hd := (hv.2.2.resolve_right fun h => he h.1).2
    rw [hw,finite_line _ _ he] at hl
    exact hs _ (finite_zero he hv.2.1).2 hd ((mul_eq_zero.mp hl).resolve_left he)
  have ho := (N.sky ht).axis_cut ha hb (by linarith only [he₁,he₂]) (by linarith only [he₁,he₂]) hu
  simpa only [hw] using ho

theorem line_rate {f : Coeff} {z : ℝ → Space} (he : Trajectory f z) (p v : Plane) (t : ℝ) :
    HasDerivAt (line p v ∘ z)
      (wedge v (hom f (z t).1 (z t).2) - radial f (z t)*line p v (z t)) t := by
  exact ((((he.Y t).sub ((he.W t).mul_const p.2)).const_mul v.1).sub
    (((he.X t).sub ((he.W t).mul_const p.1)).const_mul v.2)).congr_deriv
      (by simp [line,wedge,compact]; ring)

theorem strict_cut {f : Coeff} (N : Network f) (p v : Plane)
    (he : ∀ q ∈ N.support, line p v q = 0 → 0 < wedge v (hom f q.1 q.2)) :
    N.Sided (line p v) := by
  have hc : Continuous (line p v) := by unfold line wedge; fun_prop
  apply N.sided_of_up (fun _ _ => hc.continuousAt) _
    (fun _ _ _ h t => (line_rate h.orbit p v t).differentiableAt)
  · intro i j z h t hq
    rw [(line_rate h.orbit p v t).deriv,hq,mul_zero,sub_zero]
    exact he _ (N.track_mem h t) hq
  intro q hq h
  have hs := (N.isSaddle hq).2.1
  have hp := he _ (N.knot_mem hq) h
  have hw : line p v (compact f q) = wedge v (hom f q.1 q.2)-radial f q*line p v q := by
    simp [compact,wedge,line]; ring
  rw [hs,h,mul_zero,sub_zero] at hw
  have hj : line p v 0 = 0 := by simp [line,wedge]
  rw [hj] at hw
  exact hp.ne hw

end Chambers.Network
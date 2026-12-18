import Polar261

/-! Angular projection of a circuit contained in a half-plane. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Polar
open Chambers.Affine

variable {f g : Coeff} {G : Space → Plane}

def xval (G : Space → Plane) (p : Space) := (G p).1
def slope (G : Space → Plane) (p : Space) := (G p).2 / xval G p

structure Active (N : Network f) (g : Coeff) (G : Space → Plane) (s : ℝ) : Prop where
  frame : N.Chart g G
  cuts : N.Cuts g G
  base : vel g 0 = 0
  pos : 0 < det g 0
  sq : s^2 = 1
  sign : ∀ p ∈ N.support, 0 < s*xval G p

namespace Active
variable {N : Network f} {s : ℝ} (h : Active N g G s) {a b p : Space} {z : ℝ → Space}
include h

theorem hn : s ≠ 0 := by intro he; have ht := h.sq; norm_num [he] at ht

theorem xn (hp : p ∈ N.support) : xval G p ≠ 0 := right_ne_zero_of_mul (h.sign _ hp).ne'

theorem coord (hp : p ∈ N.support) : G p = (xval G p,xval G p*slope G p) := by
  apply Prod.ext (by rfl)
  change (G p).2 = xval G p * ((G p).2 / xval G p)
  field_simp [h.xn hp]

theorem cont (hp : p ∈ N.support) : ContinuousAt (slope G) p :=
  ((h.frame.cont _ hp).snd).div (h.frame.cont _ hp).fst (h.xn hp)

theorem knot (hp : p ∈ N.knots) :
    rate g (xval G p) (slope G p) = 0 ∧ D g (slope G p) = 0 ∧ 0 < s*E g (slope G p) := by
  have ht := N.knot_mem hp
  obtain ⟨hv,hd⟩ := h.frame.knot p hp
  rw [h.coord ht] at hv hd
  obtain ⟨h₁,h₂,h₃⟩ := zero_data h.base (h.xn ht) hv
  refine ⟨h₁,h₂,?_⟩
  rw [h₃] at hd
  have he : 0 < xval G p * E g (slope G p) := by linarith only [hd]
  apply (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (h.xn ht))).mp
  nlinarith only [mul_pos (h.sign p ht) he]

theorem active {r : ℝ} (hp : p ∈ N.support) (hr : slope G p = r)
    (he : rate g (xval G p) r = 0) : H g r ≠ 0 := by
  intro ha
  have hb : K g r = 0 := by simpa [rate,ha] using he
  have hc := h.frame.invariant_line h.base h.pos (show ((1,r):Plane) ≠ 0 by simp)
    (inactive h.base r hb ha)
  apply hc.ne hp
  rw [sub_zero,h.coord hp,hr]
  unfold wedge
  ring

theorem xrate (e : N.Track a b z) (t : ℝ) :
    HasDerivAt (xval G ∘ z) ((z t).2*xval G (z t)*
      (A g (slope G (z t)) + xval G (z t)*P g (slope G (z t)))) t := by
  have he := h.frame.X e t
  rw [h.coord (N.track_mem e t),polar h.base] at he
  exact he.congr_deriv (by ring)

theorem urate (e : N.Track a b z) (t : ℝ) :
    HasDerivAt (slope G ∘ z) ((z t).2*rate g (xval G (z t)) (slope G (z t))) t := by
  have hp := N.track_mem e t
  have hd := (h.frame.Y e t).div (h.frame.X e t) (h.xn hp)
  apply hd.congr_deriv
  rw [h.coord hp,polar h.base]
  unfold rate K H
  field_simp [h.xn hp]
  ring

theorem mobile (e : N.Track a b z) : ∃ t, slope G (z t) ≠ slope G a := by
  by_contra! hv
  have he : slope G ∘ z = fun _ => slope G a := funext hv
  let p := z 0
  have hp := N.track_mem e 0
  have hd := (h.urate e 0).deriv
  rw [he,deriv_const] at hd
  have hr := (mul_eq_zero.mp hd.symm).resolve_left (h.frame.pos _ hp).ne'
  apply h.frame.move _ _ _ e 0
  rw [h.coord hp]
  exact zero_of_stopped h.base (h.active hp rfl hr)
    (by rw [hv]; exact (h.knot e.left).2.1) hr

theorem second (e : N.Track a b z) (t : ℝ) (ha : deriv (slope G ∘ z) t = 0) :
    HasDerivAt (deriv (slope G ∘ z))
      ((z t).2^2*xval G (z t)*D g (slope G (z t))) t := by
  have hp := N.track_mem e t
  have hd : deriv (slope G ∘ z) = fun t =>
      (z t).2*rate g (xval G (z t)) (slope G (z t)) := funext fun t => (h.urate e t).deriv
  have hx := h.xrate e t
  have hu := (h.urate e t).differentiableAt.hasDerivAt
  rw [ha] at hu
  rw [hd] at ha ⊢
  have hv := (mul_eq_zero.mp ha).resolve_left (h.frame.pos _ hp).ne'
  have hh (q : ℝ → ℝ) (hq : Differentiable ℝ q) :
      HasDerivAt (fun t => q (slope G (z t))) 0 t := by
    exact ((hq _).hasDerivAt.comp t hu).congr_deriv (mul_zero _)
  have hk := hh (K g) (by unfold K B A; fun_prop)
  have hl := hh (H g) (by unfold H Q P; fun_prop)
  have he := (e.orbit.W t).mul (hk.add (hx.mul hl))
  have hi := identity g (xval G (z t)) (slope G (z t))
  rw [hv,zero_mul,add_zero] at hi
  apply he.congr_deriv
  simp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply]
  rw [←rate,hv,←hi]
  ring

end Active
end Chambers.Polar
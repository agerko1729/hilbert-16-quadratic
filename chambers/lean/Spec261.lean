import Profiles261
import Potential261

/-! Finite certificate for the equilibrium part of a chamber label.
No conclusion about periodic orbits is drawn from these data alone. -/
noncomputable section
open Set
namespace Chambers

structure Spec (f : Coeff) (S P N : Set Plane) : Prop where
  cover : ∀ p, vel f p = 0 → p ∈ S ∨ p ∈ P ∨ p ∈ N
  saddles : ∀ p ∈ S, vel f p = 0 ∧ det f p < 0
  sources : ∀ p ∈ P, vel f p = 0 ∧ 0 < det f p ∧ 0 < tr f p
  sinks : ∀ p ∈ N, vel f p = 0 ∧ 0 < det f p ∧ tr f p < 0

namespace Spec
variable {f : Coeff} {S P N : Set Plane} (h : Spec f S P N)
include h

theorem hyper : ¬ badFinite f := by
  rintro ⟨p,hp,hd⟩
  rcases h.cover p hp with hs|hr|hn
  · have := (h.saddles p hs).2
    rcases hd with h₁|⟨h₁,h₂⟩ <;> linarith
  · obtain ⟨_,hd',ht⟩ := h.sources p hr
    rcases hd with h₁|⟨h₁,h₂⟩ <;> linarith
  · obtain ⟨_,hd',ht⟩ := h.sinks p hn
    rcases hd with h₁|⟨h₁,h₂⟩ <;> linarith

theorem counts : Zeros.counts f = (S.ncard, P.ncard, N.ncard) := by
  have hs : Zeros.saddles f = S := by
    ext p
    constructor
    · rintro ⟨he,hd⟩
      rcases h.cover p he with h₁|h₂|h₃
      · exact h₁
      · exact ((h.sources p h₂).2.1.not_gt hd).elim
      · exact ((h.sinks p h₃).2.1.not_gt hd).elim
    · exact h.saddles p
  have hp : Zeros.sources f = P := by
    ext p
    constructor
    · rintro ⟨he,hd,ht⟩
      rcases h.cover p he with h₁|h₂|h₃
      · exact (hd.not_gt (h.saddles p h₁).2).elim
      · exact h₂
      · exact (ht.not_gt (h.sinks p h₃).2.2).elim
    · exact h.sources p
  have hn : Zeros.sinks f = N := by
    ext p
    constructor
    · rintro ⟨he,hd,ht⟩
      rcases h.cover p he with h₁|h₂|h₃
      · exact (hd.not_gt (h.saddles p h₁).2).elim
      · exact (ht.not_gt (h.sources p h₂).2.2).elim
      · exact h₃
    · exact h.sinks p
  simp [Zeros.counts,hs,hp,hn]

end Spec

namespace Potential

def axial (a h k e : ℝ) : Coeff := params (a+2*k) 0 h 0 k 0 e

theorem axial_zero (a h k e x y : ℝ) :
    vel (axial a h k e) (x,y) = 0 ↔
      a*x^2+e*x+k+h*y^2 = 0 ∧ (y = 0 ∨ 2*(h-k)*x+e = 0) := by
  have he : vel (axial a h k e) (x,y) =
      (a*x^2+e*x+k+h*y^2,y*(2*(h-k)*x+e)) := by
    apply Prod.ext <;> simp [vel,hom,axial,params] <;> ring
  rw [he]
  change (_,_) = (0,0) ↔ _
  simp only [Prod.mk.injEq,mul_eq_zero]

theorem axial_det (a h k e x y : ℝ) :
    det (axial a h k e) (x,y) =
      (2*a*x+e)*(2*(h-k)*x+e)-4*h*(h-k)*y^2 := by
  simp [det,axial,params]
  ring

theorem axial_tr (a h k e x y : ℝ) :
    tr (axial a h k e) (x,y) = 2*(a+h-k)*x+2*e := by
  simp [tr,axial,params]
  ring

theorem axial_infinity (a h k e : ℝ) (ha : a ≠ 0) (hh : h ≠ 0)
    (hd : h ≠ k) (ht : 2*(h-k) ≠ a) : ¬badInfinity (axial a h k e) := by
  apply infinity_regular
  · apply (leading_polynomial _).2
    left
    have he : leadResultant (axial a h k e) = a*h*(2*(h-k))^2 := by
      simp [leadResultant,axial,params,Binary.resultant]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero ha hh)
      (pow_ne_zero _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hd)))
  · have he : delta (axial a h k e) = 4*h*(2*(h-k)-a)^3 := by
      simp [delta,axial,params,Binary.delta]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hh) (pow_ne_zero _ (sub_ne_zero.mpr ht))

end Potential
end Chambers

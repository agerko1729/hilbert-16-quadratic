import OmegaCap261

/-! The antipodal case has a straight invariant line, horizontal
in the chosen frame. Its lower half-plane has strictly positive
angular speed away from the marked focus. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {M : Matrix2} {u p : Plane} {d : ℝ}

def UniqueLine (f : Coeff) := ∀ p q, ang f p = 0 → ang f q = 0 → wedge p q = 0

theorem UniqueLine.neg (h : UniqueLine f) : UniqueLine (-f) := by
  have he (p : Plane) : ang (-f) p = -ang f p := by rw [←neg_one_smul ℝ f,smul_ang,neg_one_mul]
  simpa only [UniqueLine,he,neg_eq_zero] using h

theorem UniqueLine.push (h : UniqueLine f) (hm : Pushes M u f g) : UniqueLine g := by
  intro p q hp hq
  have ha := hm.inverse.angular p
  have hb := hm.inverse.angular q
  rw [hp,mul_zero] at ha
  rw [hq,mul_zero] at hb
  have he := h _ _ ha hb
  rw [act_wedge] at he
  exact (mul_eq_zero.mp he).resolve_left hm.inverse.nonsingular

structure Cap (g : Coeff) (d : ℝ) : Prop extends Rotor g where
  depth : 0 < d
  horizontal : g 9 = 0
  left : g 3 < 0
  turn : g 10-g 3 < 0
  unique : UniqueLine g
  wall : ∀ x, (vel g (x,d)).2 = 0
  moving : ∀ x, vel g (x,d) ≠ 0

namespace Cap

theorem of_saddle (hr : Rotor g) (hd : 0 < d) (hu : UniqueLine g)
    (ha : g 9 = 0) (ht : 0 < g 3*(g 10-g 3))
    (hw : ∀ x, (vel g (x,d)).2 = 0) (hm : ∀ x, vel g (x,d) ≠ 0) : Cap g d := by
  have h₁ := hr.rot (1,0) (by simp)
  have h₂ := hw 0
  have h₃ := hw 1
  simp [initial,wedge,act,jac] at h₁
  simp [vel,hom,ha] at h₂ h₃
  have hn : g 10 < 0 := by
    by_contra! hh
    linarith only [h₁,h₂,h₃,mul_nonneg hh hd.le]
  rcases mul_pos_iff.mp ht with h|h
  · linarith only [h.1,h.2,hn]
  exact ⟨hr,hd,ha,h.1,h.2,hu,hw,hm⟩

private theorem quadratic {a b c : ℝ} (ha : a < 0) (he : ∀ t : ℝ, a*t^2+b*t+c ≠ 0) (x : ℝ) :
    a*x^2+b*x+c < 0 := by
  by_contra! hx
  have hd : 0 ≤ b^2-4*a*c := by
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg ha.le hx,sq_nonneg (2*a*x+b)]
  let D := Real.sqrt (b^2-4*a*c)
  have hs : D^2 = b^2-4*a*c := Real.sq_sqrt hd
  apply he ((-b + D)/(2*a))
  field_simp [ha.ne]
  nlinarith only [hs]

variable (h : Cap g d)
include h

theorem drift (x : ℝ) : (vel g (x,d)).1 < 0 := by
  let b := g 1+g 4*d
  let c := g 0+g 2*d+g 5*d^2
  have he (t : ℝ) : (vel g (t,d)).1 = g 3*t^2+b*t+c := by simp [vel,hom,b,c]; ring
  rw [he]
  refine quadratic h.left ?_ x
  intro t hh
  exact h.moving t (Prod.ext ((he t).trans hh) (h.wall _))

theorem edge (hp : p.2 < 0) : 0 < ang g p := by
  let x := p.1/p.2
  let a := g 10-g 3
  let b := g 11-g 4
  have he (t : ℝ) : ang g (t,1) = a*t^2+b*t+(-g 5) := by simp [ang,hom,h.horizontal,a,b]; ring
  have hx : ang g (x,1) < 0 := by
    rw [he]
    refine quadratic h.turn ?_ x
    intro t hh
    have hz : ang g (1,0) = 0 := by simp [ang,hom,h.horizontal]
    have hh' := h.unique _ _ hz ((he t).trans hh)
    simp [wedge] at hh'
  have hs : p = p.2 • (x,(1:ℝ)) := by
    ext <;> simp [x]
    field_simp [hp.ne]
  rw [hs,show ang g (p.2 • (x,(1:ℝ))) = p.2^3*ang g (x,1) by simp [ang,hom]; ring]
  exact mul_pos_of_neg_of_neg (by nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hp.ne) hp]) hx

theorem ledge (x : ℝ) : 0 < spin g (x,d) := by
  unfold spin wedge
  rw [h.wall,mul_zero,zero_sub]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg h.depth (h.drift _))

theorem positive (hp : p.2 ≤ d) (hn : p ≠ 0) : 0 < spin g p := by
  rcases lt_trichotomy p.2 0 with hy|hy|hy
  · rw [h.toRotor.total]; exact add_pos (h.rot _ hn) (h.edge hy)
  · rw [h.toRotor.total,show ang g p = 0 by simp [ang,hom,h.horizontal,hy],add_zero]
    exact h.rot _ hn
  let x := p.1*d/p.2
  have he : p = (p.2/d) • (x,d) := by ext <;> simp [x] <;> field_simp [h.depth.ne',hy.ne']
  rw [he]
  rcases hp.eq_or_lt with hs|hs
  · rw [hs,div_self h.depth.ne',one_smul]; exact h.ledge x
  exact h.toRotor.inner (fun he => h.depth.ne' (congrArg Prod.snd he)) (h.ledge x).le
    ⟨div_pos hy h.depth,(div_lt_one h.depth).mpr hs⟩

end Cap
end Chambers.Wheel

import SingleWind261

/-! Angular motion around the leftmost mark. A stopping
point in the upper half-plane necessarily points inward. -/
open Set Filter Function
noncomputable section
namespace Chambers.Single
open Chambers.Affine Chart Wheel
variable {f g : Coeff} {p q : Plane}

structure Center (f g : Coeff) (p : Plane) : Prop where
  model : Model f
  first : First f p
  push : Pushes Id2 (-p) f g

namespace Center
variable (h : Center f g p)
include h

theorem speed (q : Plane) : vel g q = vel f (p+q) := by
  have ht := h.push.forward (p+q)
  rw [act_id,act_id,show p+q+ -p=q by abel] at ht
  exact ht

theorem high (q : Plane) : hom g q 0 = hom f q 0 := by simpa [act_id] using h.push.boundary q

theorem equal : tr g 0 = tr f p ∧ det g 0 = det f p := by
  simpa [act_id] using h.push.eigenvalues p

theorem angle (q : Plane) : ang g q = ang f q := by unfold ang; rw [h.high]

theorem source : vel g 0 = 0 ∧ 0 < det g 0 ∧ 0 < tr g 0 := by
  rw [h.speed,add_zero,h.equal.1,h.equal.2]
  exact h.first.source

theorem rotor : Rotor g := by
  refine ⟨h.source.1,?_⟩
  intro v hv
  have he := h.push.derivative p
  have he' := congrArg (fun A => act A v) he
  rw [act_id,add_neg_cancel,act_comp,act_comp,act_id,act_id] at he'
  rw [initial,he']
  by_cases hy : v.2 = 0
  · have hx : v.1 ≠ 0 := fun hh => hv (Prod.ext hh hy)
    rw [show wedge v (act (jac f p) v) = p.2*v.1^2 by
      unfold wedge act; rw [Tilt.hand h.model.rect,hy]; ring]
    exact mul_pos h.first.above (sq_pos_of_ne_zero hx)
  let t := v.1/v.2
  have hw : v = v.2 • (t,1) := by ext <;> simp [t,mul_div_cancel₀ _ hy]
  rw [hw,act_scale,wedge_scale₁,wedge_scale₂,(parts h.model.rect p t).1]
  have hu := mul_pos (sq_pos_of_ne_zero hy) (positive h.model h.first t)
  unfold wedge curl at *
  nlinarith only [hu]

theorem inward {r : ℝ} (hv : q ≠ 0) (he : vel g q = r • q) (hy : 0 < p.2+q.2) (hr : r ≠ 0) : r < 0 := by
  rcases lt_or_gt_of_ne hr with hr|hr
  · exact hr
  have hh : spin g q = 0 := by unfold spin; rw [he,wedge_scale₂,wedge_fixed,mul_zero]
  rw [h.rotor.total,h.angle] at hh
  have ha : ang f q < 0 := by linarith only [hh,h.rotor.rot _ hv]
  have hs : q.2 < 0 := by
    by_contra! hu
    rcases hu.eq_or_lt with hz|hz
    · simp [ang,hom,←hz,h.model.rect.2.2.1] at ha
    exact ha.not_gt (h.model.angular _ hz)
  let s := q.2
  let t := q.1/q.2
  have hq : q = s • (t,1) := by ext <;> simp [t,s,mul_div_cancel₀ _ hs.ne]
  rw [h.speed,hq,motion h.model.rect h.first.source.1] at he
  have hx := congrArg Prod.fst he
  have h₀ := congrArg Prod.snd he
  have h₁ : lin f p t+s*top f t = r*t := by
    apply mul_left_cancel₀ (show s ≠ 0 from hs.ne)
    change s*(lin f p t+s*top f t) = r*(s*t) at hx
    linarith only [hx]
  have h₂ : slope p t+s*t = r := by
    apply mul_left_cancel₀ (show s ≠ 0 from hs.ne)
    change s*(slope p t+s*t)=r*(s*1) at h₀
    linarith only [h₀]
  have ht : 0 < t := by
    apply pos_of_mul_pos_right _ hy.le
    unfold slope s at h₂
    linarith only [h₂,hr,h.first.west]
  have hu : 0 < slope p t := by linarith only [h₂,hr,mul_neg_of_neg_of_pos (show s<0 from hs) ht]
  have hw := wind h.model h.first t hu
  have hn : lin f p t*t-slope p t*top f t = r*(t^2-top f t) := by
    linear_combination t*h₁-top f t*h₂
  rw [hn] at hw
  exact (hw.not_gt (mul_pos hr (lead h.model _))).elim

end Center
end Chambers.Single

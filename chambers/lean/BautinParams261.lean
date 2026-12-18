import BautinForce261

/-! The chart with a negative second damping root for a horizontal
order-three oscillator. The horizontal index may be negative. -/
open Function Filter Set
noncomputable section
namespace Chambers.Bautin
open FourCycles (Params)
variable {q c : ℝ}

def opposite (q c : ℝ) : Params :=
  ⟨q,(q-3+(1-3*q)/(5*c^2))/(4-2*q)^2,(4-2*q)/(1+2*q),
    (9-4*q-(7-6*q)/(5*c^2))/((1+2*q)*(4-2*q)),
    (4*q-5+(6-3*q)/(5*c^2))/(1+2*q)^2⟩

structure Range (q c : ℝ) : Prop where
  upper : q<1
  lower : 0<1+2*q
  index : q≠0
  third : 1-3*q≠0
  damping : c≠0
  strength : (1-q)*(1+2*q)^2-5*c^2*(q+3)≠0

namespace Range
variable (h : Range q c)
include h

theorem hp : (opposite q c).saddleRange := by
  exact ⟨div_pos (by linarith [h.upper]) h.lower,(sub_pos.mpr h.upper).ne',h.index,h.lower.ne'⟩

theorem p_form : (opposite q c).p = (4-2*q)/5 := by
  have h₁ := h.lower
  have h₂ : 0 < 4-2*q := by linarith [h.upper]
  unfold Params.p opposite
  dsimp
  generalize hx : 1+2*q=x at h₁ ⊢
  generalize hy : 4-2*q=y at h₂ ⊢
  field_simp
  rw [←hx,←hy]
  ring

theorem star : (opposite q c).p=(opposite q c).pStar := by
  rw [h.p_form]
  unfold Params.pStar Params.k opposite;ring

theorem alpha : (opposite q c).α=0 := by
  have h₁ := h.lower
  have h₂ : 0<4-2*q := by linarith [h.upper]
  have hc := h.damping
  have hh : (opposite q c).R (opposite q c).A=0 := by
    dsimp [Params.R,Params.xNull,opposite]
    generalize hx : 1+2*q=x at h₁ ⊢
    generalize hy : 4-2*q=y at h₂ ⊢
    field_simp
    rw [←hx,←hy]
    ring
  simp [Params.α,hh]

theorem theta : (opposite q c).θ =
    (1-3*q)*((1-q)*(1+2*q)^2-5*c^2*(q+3))/(5*c^2*(4-2*q)^2*(1-q)*(1+2*q)^2) := by
  have h₀ := sub_pos.mpr h.upper
  have h₁ := h.lower
  have h₂ : 0<4-2*q := by linarith [h.upper]
  have hc := h.damping
  dsimp [Params.θ,Params.k,opposite]
  generalize hx : 1+2*q=x at h₁ ⊢
  generalize hy : 4-2*q=y at h₂ ⊢
  field_simp
  rw [←hx,←hy]
  ring

theorem both : (opposite q c).θ=(opposite q c).β*(opposite q c).f (opposite q c).p := by
  have h₀ := sub_pos.mpr h.upper
  have h₁ := h.lower
  have h₂ : 0<4-2*q := by linarith [h.upper]
  have hc := h.damping
  rw [h.p_form]
  dsimp [Params.θ,Params.k,Params.β,Params.R,Params.xNull,Params.f,opposite]
  generalize hx : 1+2*q=x at h₁ ⊢
  generalize hy : 4-2*q=y at h₂ ⊢
  field_simp
  rw [←hx,←hy]
  ring

theorem beta : (opposite q c).β≠0 := by
  have h₀ := sub_pos.mpr h.upper
  have h₁ := h.lower
  have h₂ : 0<4-2*q := by linarith [h.upper]
  have hc := h.damping
  have ht : (opposite q c).θ≠0 := by
    rw [h.theta]
    exact div_ne_zero (mul_ne_zero h.third h.strength) (by positivity)
  rw [h.both] at ht
  exact left_ne_zero_of_mul ht

theorem no_orbit (L : FourCycles.Loop (opposite q c).field) (hs : ∃ t, 0<(L.z t).2) : False :=
  Comparison.no_upper _ h.hp (sub_pos.mpr h.upper) (by
    change 1-q ≠ 2/3
    intro hn; exact h.third (by linarith)) h.star h.alpha h.beta h.both L hs

end Range
end Chambers.Bautin

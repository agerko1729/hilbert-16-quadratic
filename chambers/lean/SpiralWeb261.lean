import SpiralTrack261
import SpiralHorizon261

/-! A network with vertices at infinity missing the horizontal
axis supplies an affine cut on each horizontal ray. -/
open Set Filter Function
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Sense
variable {f : Coeff} {p : Plane} {N : Network f} {K : Set Plane}

def extendsRay (p : Plane) (K : Set Plane) (v : Plane) := ∃ r > (0:ℝ), p+r • v ∈ K

structure AxisWeb (f : Coeff) (p : Plane) (K : Set Plane) : Prop where
  zero : vel f p = 0
  focus : Node.Focus (jac f p)
  closed : IsClosed K
  turns : ∀ q ∈ K, 0 < (jac f p).1.2*wedge (q-p) (vel f q)
  through : ∀ q ∈ K, localArc f K q
  covers : ∀ v ≠ 0, extendsRay p K v ∨ (v.2 ≠ 0 ∧ 0 ≤ (jac f p).1.2*ang f v)

theorem network_web (h : N.Pivot p) (hn : ∀ q ∈ N.knots, q.2 = 0) (hs : N.Away (1,0)) :
    ∃ K, AxisWeb f p K := by
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨S,hS⟩ := spherical_tracks (N.go a ha a ha)
  let K := up ⁻¹' S
  have hK (q : Space) (hq : q ∈ S) (hw : 0 < q.2) : affine q ∈ K := by
    change up (affine q) ∈ S
    rwa [up_affine (N.disk_mem (hS.sub hq)) hw]
  have hfocus : Node.Focus (jac f p) := by rw [Node.Focus,trace_jac,determinant_jac]; exact h.focus
  have he (q : Plane) (hq : q ∈ K) :
      0 < (jac f p).1.2*wedge (q-p) (vel f q) ∧ localArc f K q := by
    have ho : up q ∉ N.knots := fun hq => (up_pos q).ne' (hn _ hq)
    obtain ⟨i,j,z,e,he,t,ht⟩ := hS.curve (up q) hq ho
    have hw : 0 < (z t).2 := by rw [ht]; exact up_pos _
    have hj := h.affine_angular e t hw
    have hb : affine (z t) = q := by rw [ht,affine_up]
    rw [hb] at hj
    refine ⟨hj,?_⟩
    rw [←hb]
    apply (at_range e.orbit (e.orbit.height_pos hw) t).mono
    rintro _ ⟨s,rfl⟩
    exact hK _ (he (mem_range_self _)) (e.orbit.height_pos hw s)
  refine ⟨K,h.zero,hfocus,hS.size.isClosed.preimage continuous_up,fun q hq => (he q hq).1,
    fun q hq => (he q hq).2,?_⟩
  intro v hv
  obtain ⟨q,hq,t,ht,he⟩ := hS.ray h hv
  rcases (N.disk_mem (hS.sub hq)).2.eq_or_lt with hz|hw
  swap
  · left
    refine ⟨t/q.2,div_pos ht hw,?_⟩
    have h₁ : q.1 = q.2 • p + t • v := by unfold vector at he; rw [←he]; abel
    have h₂ : p + (t/q.2) • v = affine q := by
      unfold affine
      rw [h₁]
      ext <;> simp <;> field_simp
    rw [h₂]
    exact hK _ hq hw
  have h₁ : q.1 = t • v := by simpa [vector,←hz] using he
  have ha := hs _ (hS.sub hq) hz.symm
  right
  refine ⟨?_,?_⟩
  · intro h'
    simp [wedge,h₁,h'] at ha
  have hh : 0 ≤ Network.sense f p * ang f q.1 := by
    rcases hS.sub hq with hq'|⟨i,j,z,e,s,rfl⟩
    · have h' : q = (q.1,0) := Prod.ext rfl hz.symm
      have h₀ := N.isSaddle hq'
      rw [h'] at h₀
      rw [(Equator.data h₀).2.2.1,mul_zero]
    have h' := (h.turning e s).le
    simpa [Sense.speed,vector,←hz] using h'
  rw [h₁,show ang f (t • v) = t^3*ang f v by simp [ang,hom]; ring,mul_left_comm] at hh
  exact nonneg_of_mul_nonneg_right hh (pow_pos ht _)

theorem jac_turn_neg (f : Coeff) (p : Plane) : (jac (-f) p).1.2 = -(jac f p).1.2 := by simp [jac]; ring

theorem AxisWeb.neg (h : AxisWeb f p K) : AxisWeb (-f) p K := by
  refine ⟨by rw [Node.neg_vel,h.zero,neg_zero],neg_focus h.focus,h.closed,?_,?_,?_⟩
  · intro q hq
    rw [jac_turn_neg,Node.neg_vel,show ∀ v w : Plane, wedge v (-w) = -wedge v w by
      intro v w; simp [wedge]; ring,neg_mul_neg]
    exact h.turns _ hq
  · intro q hq
    obtain ⟨z,hz,hw,h₀,hK⟩ := h.through _ hq
    exact ⟨_,reverseTrack hz,by simpa using hw,by simpa using h₀,fun t => hK (-t)⟩
  intro v hv
  have he : ang (-f) v = -ang f v := by rw [←neg_one_smul ℝ f,smul_ang,neg_one_mul]
  rw [jac_turn_neg,he,neg_mul_neg]
  exact h.covers _ hv

end Chambers.Wheel

import InletRay261
open Set
noncomputable section
namespace Chambers.Sct.Inlet.Route

open Chambers.Affine Wheel
variable {L : Route} {t s x y : ℝ} {K : Set Plane}

theorem Crossing.left (h : L.Crossing t x K) (hs : s∈L.interval) (hlo : s<t) (he : L.hit s x y) :
    y<x := by
  obtain ⟨T,hT,z,h₀,h₁,hd,_⟩ := he
  obtain ⟨g,J,hG,hR,h₃,_⟩ := h.inside hs hlo
  have hi : peg y∈inner J := by
    rw [←h₁]
    apply hG.arc_enter hT (v:=fun u => (field (L.F s)).eval (z u)) hd
    · intro u _ hu;rw [field_eval];exact h₃ _ hu
    rw [h₀];exact Guard.rim_closure hR
  apply (div_lt_one h.positive).mp
  apply inner_lt hR.1
  rwa [peg_scale,div_mul_cancel₀ _ h.positive.ne']

theorem Crossing.right (h : L.Crossing t x K) (hs : s∈L.interval) (hhi : t<s)
    (he : L.hit s x y) (hy : 0<y) : x<y := by
  obtain ⟨g,J,hG,hR,h₃,_⟩ := h.outside hs hhi
  by_contra! hn
  have ha : peg y∈closure (inner J) := by
    rcases hn.eq_or_lt with rfl|hn
    · exact Guard.rim_closure hR
    exact subset_closure (peg_lt hR hy hn)
  obtain ⟨T,hT,z,h₀,h₁,hd,_⟩ := he
  let w := fun u => z (T-u)
  have h' : ∀ u∈Icc 0 T, HasDerivAt w (-vel (L.F s) (w u)) u := by
    intro u hu
    have he := (hd (T-u) ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩).scomp u ((hasDerivAt_id' u).const_sub T)
    rw [neg_one_smul,field_eval] at he
    exact he
  have hp : w T∈inner J := by
    apply hG.arc_enter hT h'
    · intro u _ hu
      rw [show wedge (vel g (w u)) (-vel (L.F s) (w u))=wedge (vel (L.F s) (w u)) (vel g (w u)) by simp [wedge];ring]
      exact h₃ _ hu
    simpa [w,h₁] using ha
  simp only [w,sub_self,h₀] at hp
  exact inner_ne hp hR.1

end Chambers.Sct.Inlet.Route

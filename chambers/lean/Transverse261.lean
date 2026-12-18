import Interior261
import DiskZeros261

/-! A transverse great semicircle rules out a directed circuit
if the only possible saddles are the two opposite representatives
of one direction. -/
open Set Filter Function
noncomputable section
namespace Chambers.Equator
variable {f : Coeff} {p q : Plane}

theorem unique_direction (hc : (dirs f).encard ≤ 1)
    (hp : saddle f (p,0)) (hq : saddle f (q,0)) : q = p ∨ q = -p := by
  obtain ⟨up,np,ap,_⟩ := data hp
  obtain ⟨uq,nq,aq,_⟩ := data hq
  apply antipodal up uq
  obtain ⟨u,t,ht,rfl⟩ := Limit.has_rep p np
  obtain ⟨v,r,hr,rfl⟩ := Limit.has_rep q nq
  rw [Limit.ang_scale] at ap aq
  have hu : u ∈ dirs f := (mul_eq_zero.mp ap).resolve_left (pow_ne_zero _ ht)
  have hv : v ∈ dirs f := (mul_eq_zero.mp aq).resolve_left (pow_ne_zero _ hr)
  rcases Set.encard_le_one_iff_eq.mp hc with he|⟨a,he⟩
  · simp [he] at hu
  · rw [he] at hu hv
    have ee : v = u := (mem_singleton_iff.mp hv).trans (mem_singleton_iff.mp hu).symm
    rw [ee]
    simp [Affine.wedge]
    ring

/-- A linear test including the vertical coordinate on the disk
corresponds to a straight line in affine coordinates. -/
theorem transverse_excludes (hc : (dirs f).encard ≤ 1)
    (hw : ∀ p, saddle f p → p.2 = 0) (L : Space →L[ℝ] ℝ)
    (hL : ∀ p ∈ disk, L p = 0 → 0 < L (compact f p)) : ¬circuit f := by
  intro he
  obtain ⟨N⟩ := network_of_circuit he
  have hs : N.Sided L := by
    apply N.sided_of_up (fun _ _ => L.continuous.continuousAt)
    · intro p hp hn
      obtain ⟨hd,hc,_⟩ := N.isSaddle hp
      have ht := hL p hd hn
      simp [hc] at ht
    · intro _ _ z e t
      exact (L.hasFDerivAt.comp_hasDerivAt t (e.orbit.ode t)).differentiableAt
    · intro _ _ z e t ht
      rw [(L.hasFDerivAt.comp_hasDerivAt t (e.orbit.ode t)).deriv]
      exact hL _ (e.orbit.mem t) ht
  obtain ⟨v,hv⟩ := N.inhabit
  obtain ⟨a,b,z,e,_,heq⟩ := N.height.incident hv (hw _ (N.isSaddle hv))
  have ha := N.isSaddle e.left
  have hb := N.isSaddle e.right
  obtain ⟨p,w⟩ := a
  obtain ⟨q,w'⟩ := b
  have hw₁ : w = 0 := hw _ ha
  have hw₂ : w' = 0 := hw _ hb
  subst w
  subst w'
  rcases unique_direction hc ha hb with he | he
  · subst q
    exact cannot_return e.toArc heq
  have hh : L (q,0) = -L (p,0) := by rw [he,show (-p,(0:ℝ)) = -(p,0) by simp,map_neg]
  rcases hs with hs|hs
  · have hp := hs _ (N.knot_mem e.left)
    have hq := hs _ (N.knot_mem e.right)
    linarith
  · have hp := hs _ (N.knot_mem e.left)
    have hq := hs _ (N.knot_mem e.right)
    linarith

end Chambers.Equator

import Sky261

/-! An invariant line through a positive-index zero can meet the
network only if it contains a finite saddle. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Network
open Chambers.Affine
variable {f g : Coeff} {N : Network f} {G : Space → Plane}
  (C : N.Sky g G) (hv : vel g 0 = 0) (hd : 0 < det g 0)
  (h₁ : g 7 = 0) (h₂ : g 9 = 0)
  (hs : ∀ q ∈ N.knots, (G q).2 = 0 → q.2 = 0)
include C hv hd h₁ h₂ hs

omit hd in
private theorem axis : N.Invariant (fun q => (G q).2)
    (fun q => g 8*q.2+g 10*(G q).1+g 11*(G q).2-radial f q) := by
  have hc : Continuous (fun q => g 8*q.2+g 10*(G q).1+g 11*(G q).2-radial f q) := by
    have := C.cont
    unfold radial hom
    fun_prop
  refine ⟨fun _ _ => C.cont.snd.continuousAt,fun _ _ => hc.continuousAt,
    fun _ _ _ e => hc.comp e.orbit.cont,?_,?_⟩
  · intro i j z e t
    exact (C.Y e t).congr_deriv (by simp [hom,(Chart.constants hv).2,h₁,h₂]; ring)
  intro a ha hy he
  have hw := hs _ ha hy
  have hr := congrArg Prod.fst (C.rest _ ha)
  have ht := (C.top _ ha hw).2.2
  apply left_ne_zero_of_mul ht.ne'
  simp only [turn,hy,h₂]
  simp [hom,hy,hw] at hr
  rw [hy,hw] at he
  linear_combination (G a).1^2*he-(G a).1*hr

theorem Sky.axis_cut : N.Sided (fun q => (G q).2) := by
  apply (axis C hv h₁ h₂ hs).sided
  intro i j z e ht
  have hx (q : Space) (hq : q ∈ N.support) (hy : (G q).2 = 0) : (G q).1 ≠ 0 := by
    intro he
    apply C.avoids hv hd hq
    rw [smul_zero]
    exact Prod.ext he hy
  have hx' (t : ℝ) := hx _ (N.track_mem e t) (ht t)
  have hw (t : ℝ) : (z t).2 ≠ 0 := by
    intro he
    apply C.equator _ _ _ e t he
    simp [ang,hom,ht t,h₂]
  let L := fun q : Space => q.2 / (G q).1
  have ends (l : Filter ℝ) [NeBot l] {a : Space} (ha : a ∈ N.knots) (h : Tendsto z l (𝓝 a)) :
      Tendsto (fun t => L (z t)^2) l (𝓝 0) := by
    have hj := C.cont.snd.continuousAt.tendsto.comp h
    have hy : (G a).2 = 0 := tendsto_nhds_unique hj (by
      change Tendsto (fun t => (G (z t)).2) _ _
      rw [show (fun t => (G (z t)).2) = fun _ => (0:ℝ) from funext ht]
      exact tendsto_const_nhds)
    have hc : ContinuousAt L a :=
      continuous_snd.continuousAt.div C.cont.fst.continuousAt (hx _ (N.knot_mem ha) hy)
    have he : L a = 0 := by simp [L,hs _ ha hy]
    simpa [he] using (hc.tendsto.comp h).pow 2
  apply Barrier.cannot_return (u := L ∘ z) (.inr ⟨ends atBot e.left e.start,ends atTop e.right e.stop⟩)
  intro t
  have hu : HasDerivAt (L ∘ z)
      (-(z t).2*(hom g (G (z t)) (z t).2).1 / (G (z t)).1^2) t :=
    ((e.orbit.W t).div (C.X e t) (hx' t)).congr_deriv (by unfold compact; ring)
  rw [hu.deriv]
  refine div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hw t)) ?_) (pow_ne_zero _ (hx' t))
  intro he
  have hz : hom g (G (z t)) (z t).2 = 0 := Prod.ext he (by simp [hom,ht t,h₁,h₂,(Chart.constants hv).2])
  rw [hom_low g G (hw t)] at hz
  exact C.moving _ _ _ e t (hw t) ((smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (hw t)))

end Chambers.Network
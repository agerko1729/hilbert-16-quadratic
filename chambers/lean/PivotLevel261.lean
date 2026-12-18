import PivotSplit261

/-! A constant transverse velocity in a radial frame separates its
two sides. An invariant separator meeting a recurrent network away
from the poles of the line must contain two finite saddle vertices. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Network.Sky
open Chambers.Affine
variable {f g : Coeff} {N : Network f} {G : Space → Plane}
    (C : N.Sky g G) (h₁ : g 7 = 0) (h₂ : g 9 = 0)
    (hw : ∀ q ∈ N.support, (G q).2 = 0 → q.2 ≠ 0)
include C h₁ h₂ hw

theorem level_constant (h₀ : g 6 ≠ 0) : N.Sided (fun q => (G q).2) := by
  let L := fun q => (G q).2
  have hc (q : Space) (_ : q ∈ N.knots) : ContinuousAt L q := C.cont.snd.continuousAt
  have hn (q : Space) (hq : q ∈ N.knots) : L q ≠ 0 := by
    intro h
    have hw := hw q (N.knot_mem hq) h
    have hl := congrArg Prod.snd (C.rest _ hq)
    change (G q).2 = 0 at h
    simp [hom,h,h₁,h₂,h₀,hw] at hl
  have hd (a b z) (e : N.Track a b z) : Differentiable ℝ (L ∘ z) :=
    fun t => (C.Y e t).differentiableAt
  have hh (a b z) (e : N.Track a b z) (t : ℝ) (h : L (z t) = 0) :
      deriv (L ∘ z) t = g 6*(z t).2^2 := by
    change (G (z t)).2 = 0 at h
    change deriv (fun t => (G (z t)).2) t = _
    rw [(C.Y e t).deriv]
    simp [hom,h,h₁,h₂]
  rcases lt_or_gt_of_ne h₀ with h₀|h₀
  · apply N.sided_of_down hc hn hd
    intro a b z e t ht
    rw [hh a b z e t ht]
    exact mul_neg_of_neg_of_pos h₀ (sq_pos_of_ne_zero (hw _ (N.track_mem e t) ht))
  apply N.sided_of_up hc hn hd
  intro a b z e t ht
  rw [hh a b z e t ht]
  exact mul_pos h₀ (sq_pos_of_ne_zero (hw _ (N.track_mem e t) ht))

theorem level_invariant (h₀ : g 6 = 0) : N.Invariant (fun q => (G q).2)
    (fun q => g 8*q.2+g 10*(G q).1+g 11*(G q).2-radial f q) := by
  have hc : Continuous (fun q => g 8*q.2+g 10*(G q).1+g 11*(G q).2-radial f q) := by
    have := C.cont
    unfold radial hom
    fun_prop
  refine ⟨fun _ _ => C.cont.snd.continuousAt,fun _ _ => hc.continuousAt,
    fun _ _ _ e => hc.comp e.orbit.cont,?_,?_⟩
  · intro i j z e t
    exact (C.Y e t).congr_deriv (by simp [hom,h₀,h₁,h₂]; ring)
  intro q hq hy he
  have hw := hw _ (N.knot_mem hq) hy
  have hr := congrArg Prod.snd (N.isSaddle hq).2.1
  have hr' : radial f q = 0 := by simpa [compact,hw] using hr
  have hu : g 8 + g 10*(low G q).1 = 0 := by
    rw [hr',hy] at he
    simp [low]
    field_simp
    linarith only [he]
  have hd := (C.knot _ hq hw).2
  have hq' : (low G q).2 = 0 := by simp [low,hy]
  simp [det,hq',h₁,h₂,hu] at hd

theorem two_ends (h₀ : g 6 = 0) (hs : ¬N.Sided (fun q => (G q).2)) :
    ∃ a ∈ N.knots, ∃ b ∈ N.knots, (G a).2 = 0 ∧ (G b).2 = 0 ∧ low G a ≠ low G b := by
  have he : ∃ i j z, N.Track i j z ∧ ∀ t, (G (z t)).2 = 0 := by
    by_contra! h
    apply hs
    apply (C.level_invariant h₁ h₂ hw h₀).sided
    intro i j z e he
    obtain ⟨t,ht⟩ := h i j z e
    exact ht (he t)
  obtain ⟨a,b,z,e,hz⟩ := he
  have hy (q : Space) (l : Filter ℝ) [NeBot l] (he : Tendsto z l (𝓝 q)) : (G q).2 = 0 := by
    have h := C.cont.snd.continuousAt.tendsto.comp he
    have he : (fun t => (G (z t)).2) = fun _ => (0:ℝ) := funext hz
    exact tendsto_nhds_unique h (by
      change Tendsto (fun t => (G (z t)).2) _ _
      rw [he]; exact tendsto_const_nhds)
  have ha := hy a _ e.start
  have hb := hy b _ e.stop
  refine ⟨a,e.left,b,e.right,ha,hb,?_⟩
  let L := fun q : Space => (G q).1 / q.2
  intro he
  have he' : L a = L b := by simpa [L,low,div_eq_inv_mul] using congrArg Prod.fst he
  have hc {q : Space} (hq : q ∈ N.knots) (h : (G q).2 = 0) : ContinuousAt L q :=
    C.cont.fst.continuousAt.div continuous_snd.continuousAt (hw _ (N.knot_mem hq) h)
  let u := fun t => L (z t)-L a
  apply Barrier.cannot_return (u:=u)
  · right
    constructor
    · simpa [u] using (((hc e.left ha).tendsto.comp e.start).sub_const (L a)).pow 2
    simpa [u,he'] using (((hc e.right hb).tendsto.comp e.stop).sub_const (L a)).pow 2
  intro t
  have hn := hw _ (N.track_mem e t) (hz t)
  have hd : HasDerivAt u ((hom g (G (z t)) (z t).2).1 / (z t).2) t := by
    apply (((C.X e t).div (e.orbit.W t) hn).sub_const (L a)).congr_deriv
    unfold compact
    field_simp
    ring
  rw [hd.deriv]
  refine div_ne_zero (fun h => ?_) hn
  have hj : hom g (G (z t)) (z t).2 = 0 := Prod.ext h (by simp [hom,h₀,h₁,h₂,hz t])
  rw [hom_low g G hn] at hj
  exact C.moving _ _ _ e t hn ((smul_eq_zero.mp hj).resolve_left (pow_ne_zero _ hn))

end Chambers.Network.Sky
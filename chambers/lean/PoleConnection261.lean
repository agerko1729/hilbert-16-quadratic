import PoleForce261

/-! A connection between two poles in a radial frame must lie
in the invariant parallel line whenever the normal linear slope
has been translated to zero on that line. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Network
open Chambers.Affine
variable {f g : Coeff} {N : Network f} {G : Space → Plane} {a b : Space} {z : ℝ → Space}

theorem inner_link (N : Network f) : ∃ i j z, N.Track i j z ∧ ∀ t, 0 < (z t).2 := by
  by_contra! h
  apply N.strict_no (primitive f) (fun _ _ => (continuous_primitive _).continuousAt)
  intro i j z e
  apply e.orbit.boundary_increase
  obtain ⟨s,hs⟩ := h _ _ _ e
  intro t
  exact le_antisymm (le_of_not_gt fun ht => hs.not_gt (e.orbit.height_pos ht s)) (e.orbit.mem t).2

theorem pole_radial (e : N.Track a b z) (ha : a.2 = 0) (hb : b.2 = 0)
    (hz : ∀ t, 0 < (z t).2) : radial f a < 0 ∧ 0 < radial f b := by
  have h := N.height
  have ha' := (h.value a e.left).tendsto.comp e.start
  have hb' := (h.value b e.right).tendsto.comp e.stop
  rw [ha] at ha'
  rw [hb] at hb'
  have h₁ := Barrier.goes_left (h.ode _ _ _ e) ha' ((h.rate _ e.left).tendsto.comp e.start)
    (fun t => (hz t).ne')
  have h₂ := Barrier.goes_right (h.ode _ _ _ e) hb' ((h.rate _ e.right).tendsto.comp e.stop)
    (fun t => (hz t).ne')
  exact ⟨neg_pos.mp (h₁.lt_of_ne (h.normal _ e.left ha).symm),
    neg_neg_iff_pos.mp (h₂.lt_of_ne (h.normal _ e.right hb))⟩

theorem Sky.pole_normal (C : N.Sky g G) (ha : a ∈ N.knots) (hw : a.2 = 0)
    (hy : (G a).2 = 0) : 0 < (g 10*(G a).1 - radial f a)*radial f a := by
  have hr := congrArg Prod.fst (C.rest a ha)
  have ht := C.top a ha hw
  have hn : (G a).1 ≠ 0 := fun h => ht.1 (Prod.ext h hy)
  simp [hom,hy,hw] at hr
  have hk : g 3*(G a).1 = radial f a := mul_right_cancel₀ hn (by linarith only [hr])
  have hs := ht.2.2
  simp only [turn,radial,hom,hy] at hs
  rw [←hk]
  by_contra! hv
  nlinarith only [hs,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((G a).1^2)) hv]

theorem Sky.pole_force (C : N.Sky g G) (h₁ : g 7 = 0) (h₂ : g 9 = 0)
    (hk : ∀ q ∈ N.knots, q.2 = 0 ∧ (G q).2 = 0)
    (e : N.Track a b z) (hw : ∀ t, 0 < (z t).2) :
    g 6 = 0 ∧ ∀ t, (G (z t)).2 = 0 := by
  let B := fun q => g 8*q.2+g 10*(G q).1+g 11*(G q).2-radial f q
  have hc : Continuous B := by
    have := C.cont
    unfold B radial hom
    fun_prop
  have ht (q : Space) (hq : q ∈ N.knots) : 0 < B q*radial f q := by
    obtain ⟨hw,hy⟩ := hk _ hq
    simpa [B,hw,hy] using C.pole_normal hq hw hy
  have h := pole_radial e (hk _ e.left).1 (hk _ e.right).1 hw
  have ha : B a < 0 := ((mul_pos_iff.mp (ht _ e.left)).resolve_left fun h' => h.1.not_gt h'.2).1
  have hb : 0 < B b := (mul_pos_iff_of_pos_right h.2).mp (ht _ e.right)
  have hu (t : ℝ) : HasDerivAt (fun t => (G (z t)).2)
      (B (z t)*(G (z t)).2 + g 6*(z t).2^2) t :=
    (C.Y e t).congr_deriv (by simp [B,hom,h₁,h₂]; ring)
  have h₃ := C.cont.snd.continuousAt.tendsto.comp e.start
  have h₄ := C.cont.snd.continuousAt.tendsto.comp e.stop
  rw [(hk _ e.left).2] at h₃
  rw [(hk _ e.right).2] at h₄
  exact Barrier.vanishing_force (hc.comp e.orbit.cont) hu (fun t => sq_pos_of_pos (hw t))
    h₃ h₄ (hc.continuousAt.tendsto.comp e.start) (hc.continuousAt.tendsto.comp e.stop) ha hb

end Chambers.Network
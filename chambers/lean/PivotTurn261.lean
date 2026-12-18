import PivotSpin261

/-! Every moving point of a marked network has the angular sense
of its focus. Vertices, including those on the equator, can have
zero angular velocity. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Network.Pivot
open Chambers.Affine Chambers.Sense
variable {f : Coeff} {N : Network f} {p : Plane} {i j : Space} {z : ℝ → Space}
    (h : N.Pivot p)
include h

theorem turning (e : N.Track i j z) (t : ℝ) : 0 < sense f p*speed f p (z t) := by
  let s := sense f p
  let U := fun t => s*speed f p (z t)
  let V := fun t => s*normE f p (vector p (z t))
  have hn (x : ℝ) := h.vector_ne (N.track_mem e x)
  have ht : Differentiable ℝ (speed f p ∘ z) := by
    have hz : Differentiable ℝ z := fun t => (e.orbit.ode t).differentiableAt
    unfold speed K L vector act ang hom wedge
    fun_prop
  have hu (x : ℝ) : HasDerivAt U (s*deriv (speed f p ∘ z) x) x :=
    (ht x).hasDerivAt.const_mul s
  have hv (x : ℝ) : HasDerivAt V
      (U x*E' f p (vector p (z x))/(Affine.sq (vector p (z x)))^5) x :=
    observer e.orbit h.zero (hn x) s
  have hb (x : ℝ) (hx : U x = 0) : 0 < deriv U x * V x := by
    have hr := stopped_sign e.orbit h.zero (hn x) (right_ne_zero_of_mul (h.rotation (hn x)).ne')
      ((mul_eq_zero.mp hx).resolve_left h.sense_ne)
    rw [(hu x).deriv]
    unfold V s
    nlinarith only [mul_pos (sq_pos_of_ne_zero h.sense_ne) hr]
  have hd (x : ℝ) (hx : U x < 0) (he : 0 < E' f p (vector p (z x))) : deriv V x < 0 := by
    rw [(hv x).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx he) (pow_pos (sq_pos (hn x)) _)
  have hc (x : ℝ) (hx : U x < 0) (he : V x = 0) : deriv V x < 0 := by
    apply hd x hx
    apply h.chord (N.track_mem e x) hx
    have hk := (mul_eq_zero.mp he).resolve_left h.sense_ne
    exact (div_eq_zero_iff.mp hk).resolve_right (pow_ne_zero _ (sq_pos (hn x)).ne')
  have enddata {q : Space} {l : Filter ℝ} (hq : q ∈ N.knots) (hz : Tendsto z l (𝓝 q)) :
      Tendsto V l (𝓝 0) ∧ ∀ᶠ x in l, U x < 0 → deriv V x < 0 := by
    have hk := h.knot hq
    have h₁ : Continuous (fun q => E f p (vector p q)) := by
      unfold E vector D K Q L ang hom act wedge
      fun_prop
    have h₂ : Continuous (fun q => E' f p (vector p q)) := by
      unfold E' K' D' vector D K Q' Q L turn ang hom act wedge perp SaddleForm.matrix
      fun_prop
    have h₃ : Continuous (fun q => Affine.sq (vector p q)^4) := by
      unfold vector Affine.sq
      fun_prop
    have hp := ((h₁.continuousAt.div h₃.continuousAt
      (pow_ne_zero _ (sq_pos (h.vector_ne (N.knot_mem hq))).ne')).tendsto.comp hz).const_mul s
    constructor
    · simpa [V,normE,hk.1] using hp
    filter_upwards [(h₂.continuousAt.tendsto.comp hz).eventually (eventually_gt_nhds hk.2)] with x hx hu
    exact hd x hu hx
  obtain ⟨ha,ha'⟩ := enddata e.left e.start
  obtain ⟨hb',hb''⟩ := enddata e.right e.stop
  exact RadialSense.always (fun x => (hu x).differentiableAt)
    (fun x => (hv x).differentiableAt) hb hc hb' ha hb'' ha' t

theorem angular (e : N.Track i j z) (t : ℝ) :
    0 < sense f p*wedge (vector p (z t)) (hom f (z t).1 (z t).2) := by
  rw [wedge_speed h.zero]
  exact h.turning e t

theorem affine_angular (e : N.Track i j z) (t : ℝ) (hw : 0 < (z t).2) :
    0 < sense f p*wedge (affine (z t)-p) (vel f (affine (z t))) := by
  have hq : vector p (z t) = (z t).2 • (affine (z t)-p) := by
    ext <;> simp [vector,affine] <;> field_simp
  have he := h.angular e t
  rw [hq,hom_affine hw.ne'] at he
  apply (mul_pos_iff_of_pos_left (pow_pos hw 3)).mp
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linarith only [he]

end Chambers.Network.Pivot
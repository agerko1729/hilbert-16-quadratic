import PivotDissipate261

/-! Simultaneous circuits on both sides of an invariant line through
two saddles imply zero trace at both off-line equilibria. -/
open Filter Set
noncomputable section
namespace Chambers.Dissipation
variable {g : Coeff}

theorem laws (h : ∀ x : ℝ, (vel g (x,0)).2 = 0)
    {u v : ℝ} (hn : u*v < 0) (hu : vel g (0,u) = 0) (hv : vel g (0,v) = 0) :
    g 6 = 0 ∧ g 7 = 0 ∧ g 8 = 0 ∧ g 9 = 0 ∧ g 11 = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  simp [vel,hom] at h₀ h₁ h₂
  have ha : g 7 = 0 := by linarith only [h₁,h₂]
  have hb : g 9 = 0 := by linarith only [h₀,h₁,h₂]
  have hc (t : ℝ) (ht : t ≠ 0) (he : vel g (0,t) = 0) : g 8 + g 11*t = 0 := by
    have he' := congrArg Prod.snd he
    simp [vel,hom,h₀] at he'
    exact (mul_eq_zero.mp (show t*(g 8+g 11*t) = 0 by linarith only [he'])).resolve_left ht
  have h₃ := hc u (left_ne_zero_of_mul hn.ne) hu
  have h₄ := hc v (right_ne_zero_of_mul hn.ne) hv
  have he : g 11*(u-v) = 0 := by linarith only [h₃,h₄]
  have hne : u-v ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at hn; exact (mul_self_nonneg _).not_gt hn
  have hh := (mul_eq_zero.mp he).resolve_right hne
  exact ⟨h₀,ha,by simpa [hh] using h₃,hb,hh⟩

theorem form (h : ∀ x : ℝ, (vel g (x,0)).2 = 0)
    {u v r s : ℝ} (hn : u*v < 0) (hu : vel g (0,u) = 0) (hv : vel g (0,v) = 0)
    (hr : vel g (r,0) = 0) (hs : vel g (s,0) = 0) (he : r ≠ s)
    (ha : det g (r,0) < 0) (hb : det g (s,0) < 0) : Form g := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := laws h hn hu hv
  refine ⟨fun p => by simp [vel,hom,h₀,h₁,h₂,h₃,h₄],?_⟩
  have h₅ := congrArg Prod.fst hr
  have h₆ := congrArg Prod.fst hs
  simp [vel,hom] at h₅ h₆
  have h₇ := (mul_eq_zero.mp (show (r-s)*(g 1+g 3*(r+s)) = 0 by
    linarith only [h₅,h₆])).resolve_left (sub_ne_zero.mpr he)
  have h₈ : g 1 = -(g 3*(r+s)) := eq_neg_of_add_eq_zero_left h₇
  simp [det,h₁,h₂,h₃,h₈] at ha hb
  by_contra! h
  nlinarith only [ha,hb,mul_nonneg h (sq_nonneg (r-s))]

private theorem agrees {u : ℝ → ℝ} (hc : Continuous u) (hn : ∀ t, u t ≠ 0) (t s : ℝ) :
    0 < u t*u s := by
  by_contra! h
  let v := fun x => u t*u x
  have hh : Continuous v := continuous_const.mul hc
  have hp : 0 ≤ v t := mul_self_nonneg _
  obtain ⟨a,ha⟩ := intermediate_value_univ s t hh ⟨h,hp⟩
  exact (mul_ne_zero (hn t) (hn a)) ha

variable {f : Coeff} {N : Network f} {G : Space → Plane}
    (C : N.Chart g G) (h : Form g) (hk : ∀ q ∈ N.knots, (G q).2 = 0)
include C h hk

theorem sample {p : Space} (hp : p ∈ N.support) (hy : (G p).2 ≠ 0) :
    ∃ y : ℝ, 0 < (G p).2*y ∧ g 1+g 4*y = 0 := by
  rcases hp with hp|⟨i,j,z,e,t,rfl⟩
  · exact (hy (hk _ hp)).elim
  let B := fun s => (z s).2*g 10*(G (z s)).1
  let u := fun s => (G (z s)).2
  let v := fun s => g 1+g 4*u s
  have he (s : ℝ) : HasDerivAt u (B s*u s) s := by
    exact (C.Y e s).congr_deriv (by rw [h.law]; unfold B u; ring)
  have hc : Continuous B := (e.orbit.cont.snd.mul continuous_const).mul
    (continuous_iff_continuousAt.mpr fun t => (C.X e t).continuousAt)
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  have hv : Continuous v := continuous_const.add (continuous_const.mul hu)
  have hn (s : ℝ) : u s ≠ 0 := by
    intro h
    have ht := Barrier.linear_constant hc he t s
    rw [h,mul_zero] at ht
    exact mul_ne_zero (Barrier.scale_pos B t).ne' hy ht
  by_cases hx : ∃ s, v s = 0
  · obtain ⟨s,hs⟩ := hx
    exact ⟨u s,agrees hu hn t s,hs⟩
  have hx' : ∀ s, v s ≠ 0 := by simpa using hx
  exact (unidirectional C h e (hk _ e.left) (hk _ e.right) hn (agrees hv hx' t)).elim

theorem neutralized {p q : Space} (hp : p ∈ N.support) (hq : q ∈ N.support)
    (hn : (G p).2*(G q).2 < 0) : g 1 = 0 ∧ g 4 = 0 := by
  obtain ⟨u,hu,hu'⟩ := sample C h hk hp (left_ne_zero_of_mul hn.ne)
  obtain ⟨v,hv,hv'⟩ := sample C h hk hq (right_ne_zero_of_mul hn.ne)
  have he : u-v ≠ 0 := by
    intro h'
    rw [sub_eq_zero.mp h'] at hu
    nlinarith only [mul_pos hu hv,mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg v)]
  have hx : g 4 = 0 := (mul_eq_zero.mp (show g 4*(u-v) = 0 by linarith only [hu',hv'])).resolve_right he
  exact ⟨by simpa [hx] using hu',hx⟩

end Chambers.Dissipation
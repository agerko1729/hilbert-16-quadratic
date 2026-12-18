import ReciprocalGain261

/-! Strict gain excludes returns across a finite turn, and both
endpoints on the equator have identical gain. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart.Gain

variable {f : Coeff} {z : ℝ → Space} {q : Space} {i c l t : ℝ}

def Certificate (f : Coeff) (i : ℝ) :=
  ∃ c l, c ≠ 0 ∧ ∀ x, 0 < i*x → 0 < l * test f c x

theorem zero (hf : Rect f) (hy : q.1.2 ≠ 0) (ha : X f q = 0) (hb : R f (Z q) = 0) :
    compact f q = 0 := by
  have hk : q.1.1 = -f 6*Z q^2*q.1.2 := (div_eq_iff hy).mp (by unfold X at ha;linarith only [ha])
  have he : q.2 = Z q*q.1.2 := (div_mul_cancel₀ _ hy).symm
  have hu : hom f q.1 q.2 = 0 := by
    obtain ⟨a,b,c,d,e⟩ := hf
    ext <;> simp only [hom,Prod.fst_zero,Prod.snd_zero,hk,he,a,b,c,d,e]
    · unfold R at hb
      linear_combination q.1.2^2 * hb
    ring
  simp [compact,radial,hu]

theorem increases (hf : Rect f) (hk : 1 < f 3) (h : Trajectory f z)
    (hw : ∀ t, 0 < (z t).2) (hy : ∀ t, 0 < i*(z t).1.2)
    (hc : c ≠ 0) (ht : ∀ x, 0 < i*x → 0 < l*test f c x) :
    let G := fun t => i*l*gain f c (z t)
    Monotone G ∧ ¬∃ v, ∀ t, G t = v := by
  let G := fun t => i*l*gain f c (z t)
  let B := fun t => (i*(z t).1.2)*c^2 * Real.exp (E f c (z t)) * (l*test f c (Z (z t)))
  have hn (t : ℝ) := right_ne_zero_of_mul (hy t).ne'
  have hp (t : ℝ) : 0 < B t := by
    have ha := div_pos_iff.mpr (mul_pos_iff.mp (hy t))
    have hb : 0 < i*Z (z t) := by
      unfold Z
      rw [show i*((z t).2/(z t).1.2) = (i/(z t).1.2)*(z t).2 by ring]
      exact mul_pos ha (hw t)
    exact mul_pos (mul_pos (mul_pos (hy t) (sq_pos_of_ne_zero hc)) (Real.exp_pos _)) (ht _ hb)
  have hd (t) : HasDerivAt G (B t * W f (z t)^2) t :=
    ((rate c hf hk h (hn t) (hw t).ne').const_mul (i*l)).congr_deriv (by unfold B;ring)
  refine ⟨monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv.symm ▸ mul_nonneg (hp t).le (sq_nonneg _)),?_⟩
  rintro ⟨v,hv⟩
  have hx (t) : X f (z t) = 0 := by
    have hh := (hd t).deriv
    rw [show G = fun _ => v from funext hv,deriv_const] at hh
    have hr : W f (z t) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hh.symm).resolve_left (hp t).ne')
    have hu : 0 < H f (Z (z t)) :=
      Real.rpow_pos_of_pos (sq_pos_of_ne_zero (div_ne_zero (hw t).ne' (hn t))) _
    exact (mul_eq_zero.mp hr).resolve_left hu.ne'
  have hr := (rate_X hf h (hn 0)).deriv
  rw [show X f ∘ z = fun _ => 0 from funext hx,deriv_const,hx 0] at hr
  have he : R f (Z (z 0)) = 0 := by
    have := (mul_eq_zero.mp hr.symm).resolve_left (hn 0)
    linarith only [this]
  exact h.moving 0 (zero hf (hn 0) (hx 0) he)

theorem Certificate.orbit (C : Certificate f i) (hf : Rect f) (hk : 1 < f 3)
    (h : ClosedOrbit f z t) (hy : ∀ t, 0 < i*(z t).1.2) : False := by
  obtain ⟨c,l,hc,ht⟩ := C
  obtain ⟨hm,hn⟩ := increases hf hk h.toTrajectory h.interior hy hc ht
  have he (a b : ℝ) : i*l*gain f c (z a) ≤ i*l*gain f c (z b) := by
    obtain ⟨d,hd,he⟩ := h.periodic.exists_mem_Ioc h.pos b a
    rw [he]
    exact hm hd.1.le
  exact hn ⟨_,fun t => le_antisymm (he t 0) (he 0 t)⟩

theorem Certificate.track (C : Certificate f i) (hf : Rect f) (hk : 1 < f 3)
    {N : Network f} (hy : ∀ p ∈ N.support, 0 < i*p.1.2)
    {a b : Space} (e : N.Track a b z) (ha : a.2 = 0) (hb : b.2 = 0) (hw : 0 < (z t).2) : False := by
  obtain ⟨c,l,hc,ht⟩ := C
  obtain ⟨hm,hn⟩ := increases hf hk e.orbit (e.orbit.height_pos hw) (fun s => hy _ (N.track_mem e s)) hc ht
  have hu {v : Filter ℝ} {p : Space} (hp : p ∈ N.knots) (he : p.2 = 0) (hz : Tendsto z v (𝓝 p)) :
      Tendsto (fun t => i*l*gain f c (z t)) v (𝓝 (i*l*(-1))) := by
    have hr := ((cont c hk (right_ne_zero_of_mul (hy _ (N.knot_mem hp)).ne')).tendsto.comp hz).const_mul (i*l)
    rwa [equator c hk he] at hr
  exact hn ⟨_,fun s => le_antisymm
    (ge_of_tendsto (hu e.right hb e.stop) ((eventually_ge_atTop s).mono fun _ h => hm h))
    (le_of_tendsto (hu e.left ha e.start) ((eventually_le_atBot s).mono fun _ h => hm h))⟩

end Chambers.Chart.Gain

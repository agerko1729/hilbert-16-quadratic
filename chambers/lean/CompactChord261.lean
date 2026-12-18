import Rays261

/-! Slope acceleration and the chord obstruction on the compactification.
For a stopped slope the sign of its second derivative is the sign of
the polynomial detecting the saddle knots. -/
open Set Filter
noncomputable section
namespace Chambers.Network.Screen
open Chambers.Affine Chambers.Polar
variable {f g : Coeff} {N : Network f} {G : Space → Plane}
    (C : N.Screen g G) {a b q : Space} {z : ℝ → Space}
include C

theorem second (e : N.Track a b z) (t : ℝ) (ha : deriv (slope G ∘ z) t = 0) :
    ∃ k > 0, HasDerivAt (deriv (slope G ∘ z)) (k*signed g (slope G (z t))) t := by
  have hp := N.track_mem e t
  have hd : deriv (slope G ∘ z) = fun t =>
      xval G (z t)*speed g (invdist G (z t)) (slope G (z t)) :=
    funext fun t => (C.urate e t).deriv
  have hx := C.sky.X e t
  have hu := (C.urate e t).differentiableAt.hasDerivAt
  rw [ha] at hu
  rw [hd] at ha ⊢
  have hv := (mul_eq_zero.mp ha).resolve_left (C.xn hp)
  have hh (q : ℝ → ℝ) (hq : Differentiable ℝ q) :
      HasDerivAt (fun t => q (slope G (z t))) 0 t :=
    ((hq _).hasDerivAt.comp t hu).congr_deriv (mul_zero _)
  have hk := hh (K g) (smoothK g)
  have hl := hh (H g) (smoothH g)
  have he := hx.mul (hl.add ((C.mrate e t).mul hk))
  have hn := C.active hp rfl hv
  refine ⟨(xval G (z t)/K g (slope G (z t)))^2,
    sq_pos_of_ne_zero (div_ne_zero (C.xn hp) hn),?_⟩
  apply he.congr_deriv
  simp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply]
  rw [←speed,hv,signed,(stopped hv).1,(stopped hv).2]
  field_simp
  unfold xval
  ring

private theorem cut_sign {r m k : ℝ} {v : Plane} (hm : 0 < m) (hq : q ∈ N.support)
    (hr : slope G q = r) (ha : 0 < k*wedge v (G q-q.2 • ((m⁻¹,m⁻¹*r):Plane))) :
    0 < k*(m-invdist G q)*wedge v (1,r) := by
  have hx : 0 < xval G q := C.pos _ hq
  apply (mul_pos_iff_of_pos_left hx).mp
  have he : xval G q * (k*(m-invdist G q)*wedge v (1,r)) =
      m*(k*wedge v (G q-q.2 • ((m⁻¹,m⁻¹*r):Plane))) := by
    rw [C.coord hq,hr,C.height hq]
    simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
  rw [he]; exact mul_pos hm ha

theorem chord {p q : Space} (hp : p ∈ N.support) (hq : q ∈ N.support)
    {r : ℝ} (hr : signed g r = 0) (hd : deriv (signed g) r ≤ 0)
    (ha : slope G p = r) (hb : slope G q = r)
    (h₁ : speed g (invdist G p) r < 0) (h₂ : 0 < speed g (invdist G q) r) : False := by
  let X := fun t : ℝ => (1-t)*invdist G p + t*invdist G q
  have hc : Continuous (fun t => speed g (X t) r) := by unfold speed X; fun_prop
  have ht : 0 ∈ Icc (speed g (X 0) r) (speed g (X 1) r) := by simp [X,h₁.le,h₂.le]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ht
  change speed g (X t) r = 0 at he
  have ht₁ : 0 < t := by
    rcases ht.1.eq_or_lt with he'|he'
    · simp [X,←he'] at he; exact (h₁.ne he).elim
    exact he'
  have ht₂ : 0 < 1-t := by
    rcases ht.2.eq_or_lt with he'|he'
    · simp [X,he'] at he; exact (h₂.ne' he).elim
    exact sub_pos.mpr he'
  have hm : 0 < X t := by
    rcases (C.mn hp).eq_or_lt with hv|hv
    · have hw : 0 < invdist G q := lt_of_le_of_ne (C.mn hq) (fun hw => by
        rw [hw.symm.trans hv] at h₂; exact h₁.not_gt h₂)
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht₂.le (C.mn hp)) (mul_pos ht₁ hw)
    exact add_pos_of_pos_of_nonneg (mul_pos ht₂ hv) (mul_nonneg ht₁.le (C.mn hq))
  obtain ⟨hv,hj⟩ := speed_index C.base hm (C.active hp ha he) he hr
  obtain ⟨v,hv⟩ := C.cuts _ hv (le_of_not_gt (mt hj.mp hd.not_gt))
  obtain ⟨k,_,hk⟩ := hv.scale
  have h₁ := C.cut_sign hm hp ha (hk _ hp)
  have h₂ := C.cut_sign hm hq hb (hk _ hq)
  have hh := add_pos (mul_pos ht₂ h₁) (mul_pos ht₁ h₂)
  unfold X at hh
  linarith only [hh]

theorem separate (r : ℝ) (hr : signed g r = 0) (hd : deriv (signed g) r ≤ 0) :
    N.Sided (fun p => slope G p-r) := by
  let L := fun p => slope G p-r
  have hc (p : Space) (hp : p ∈ N.knots) : ContinuousAt L p :=
    (C.cont (N.knot_mem hp)).sub continuousAt_const
  have hn (p : Space) (hp : p ∈ N.knots) : L p ≠ 0 := by
    intro he
    have ht := (C.knot hp).2
    rw [sub_eq_zero.mp he] at ht
    exact hd.not_gt ht
  have hder {a b z} (e : N.Track a b z) (t : ℝ) :
      HasDerivAt (L ∘ z) (xval G (z t)*speed g (invdist G (z t)) (slope G (z t))) t :=
    (C.urate e t).sub_const r
  have hf (a b z) (e : N.Track a b z) : Differentiable ℝ (L ∘ z) :=
    fun t => (hder e t).differentiableAt
  by_cases he : ∃ p ∈ N.support, slope G p = r ∧ speed g (invdist G p) r < 0
  · obtain ⟨p,hp,ha,hh⟩ := he
    apply N.sided_of_down hc hn hf
    intro i j z e t ht
    have ht' := sub_eq_zero.mp ht
    have hq := N.track_mem e t
    rw [(hder e t).deriv,ht']
    exact mul_neg_of_pos_of_neg (C.pos _ hq)
      ((lt_or_gt_of_ne (C.track_ne e t ht' hr)).resolve_right (C.chord hp hq hr hd ha ht' hh))
  apply N.sided_of_up hc hn hf
  intro i j z e t ht
  have ht' := sub_eq_zero.mp ht
  have hq := N.track_mem e t
  rw [(hder e t).deriv,ht']
  exact mul_pos (C.pos _ hq)
    ((lt_or_gt_of_ne (C.track_ne e t ht' hr)).resolve_left fun hv => he ⟨_,hq,ht',hv⟩)

theorem impossible : False := by
  have hs : N.Scalar (slope G) (signed g) :=
    ⟨fun t => (derivative g t).differentiableAt,fun _ h => C.cont (N.knot_mem h),
      fun _ h => (C.knot h).1,C.separate,fun _ _ _ e t => (C.urate e t).differentiableAt,
      fun _ _ _ e => C.mobile e,fun _ _ _ e => C.second e⟩
  exact hs.impossible

end Chambers.Network.Screen
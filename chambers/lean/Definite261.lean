import NoOpp261
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp

/-!
# A definite linear combination

A stereographic coordinate on the directions of the values of the two
forms has a minimum m and a maximum M on the unit sphere. The absence
of opposite directions implies 1+mM > 0. This yields the required
strict separating functional explicitly.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ternary

private def R (u v : Plane) : Plane := (u.1*v.1+u.2*v.2, u.1*v.2-u.2*v.1)

private lemma R_scale (u v : Plane) (t : ℝ) : R u (t • v) = t • R u v := by
  ext <;> simp [R] <;> ring

private lemma R_norm {u : Plane} (h : u ≠ 0) : 0 < u.1^2 + u.2^2 := by
  have he := Lyap.dot_pos (u := (u,0)) (by simpa using h)
  simpa [dot,pow_two] using he

private lemma R_inj {u : Plane} (h : u ≠ 0) : Function.Injective (R u) := by
  intro v w he
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  dsimp only [R] at ex ey
  have hd := (R_norm h).ne'
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    linear_combination u.1*ex - u.2*ey
  · apply mul_left_cancel₀ hd
    linear_combination u.2*ex + u.1*ey

private def a (f : Coeff) (p : Space) : Plane := R (H f Lyap.e₁) (H f p)

private lemma e_ne : Lyap.e₁ ≠ 0 := by simp [Lyap.e₁]

private lemma a_ne {f : Coeff} (hf : Regular f) {p : Space} (hp : p ≠ 0) : a f p ≠ 0 := by
  intro h
  apply hf p hp
  apply R_inj (hf _ e_ne)
  change a f p = _
  rw [h]
  simp [R]
  rfl

private lemma a_not_opposite {f : Coeff} (hf : Regular f) {p q : Space} (hp : p ≠ 0)
    {t : ℝ} (ht : 0 < t) : a f q ≠ (-t) • a f p := by
  intro hh
  apply no_opposite hf hp ht
  apply R_inj (hf _ e_ne)
  rw [R_scale]
  exact hh

private def den (w : Plane) := Real.sqrt (w.1^2+w.2^2) + w.1
private def angle (w : Plane) := w.2 / den w

private lemma den_pos {f : Coeff} (hf : Regular f) {p : Space} (hp : p ≠ 0) :
    0 < den (a f p) := by
  let z := a f p
  have hn : 0 < z.1^2+z.2^2 := R_norm (a_ne hf hp)
  have hs := Real.sq_sqrt hn.le
  have ht := Real.sqrt_pos.2 hn
  change 0 < Real.sqrt (z.1^2+z.2^2) + z.1
  by_contra! hd
  have h₁ : z.1 < 0 := by linarith
  have h₂ : z.2 = 0 := by nlinarith
  let u := H f Lyap.e₁
  have hu : 0 < u.1^2+u.2^2 := R_norm (hf _ e_ne)
  have he : a f Lyap.e₁ = (u.1^2+u.2^2,0) := by
    change R u u = _
    ext <;> simp [R] <;> ring
  have hneg := a_not_opposite hf (q := p) e_ne (div_pos (neg_pos.mpr h₁) hu)
  apply hneg
  rw [he]
  change z = (-(-z.1/(u.1^2+u.2^2))) • (u.1^2+u.2^2,0)
  apply Prod.ext
  · change z.1 = -(-z.1/(u.1^2+u.2^2)) * (u.1^2+u.2^2)
    field_simp
  · simpa using h₂

private def unit (t : ℝ) : Plane := ((1-t^2)/2,t)

private lemma polar (z : Plane) (h : 0 < den z) :
    z = den z • unit (angle z) := by
  have hs : (den z)^2 - 2*den z*z.1 = z.2^2 := by
    unfold den
    nlinarith only [Real.sq_sqrt (add_nonneg (sq_nonneg z.1) (sq_nonneg z.2))]
  apply Prod.ext
  · change z.1 = den z * ((1-(z.2/den z)^2)/2)
    field_simp
    nlinarith only [hs]
  · change z.2 = den z * (z.2 / den z)
    field_simp

private lemma opposite_unit {s t : ℝ} (h : 1 + s*t = 0) :
    unit t = (-t^2) • unit s := by
  apply Prod.ext
  · change (1-t^2)/2 = (-t^2)*((1-s^2)/2)
    linear_combination (1-s*t)/2 * h
  · change t = (-t^2)*s
    linear_combination t * h

def direction (f : Coeff) (p : Space) : ℝ := angle (a f p)

private lemma direction_neq {f : Coeff} (hf : Regular f) {p q : Space}
    (hp : p ≠ 0) (hq : q ≠ 0) : 1 + direction f p * direction f q ≠ 0 := by
  intro h
  have dp := den_pos hf hp
  have dq := den_pos hf hq
  let u := den (a f p)
  let v := den (a f q)
  let s := direction f p
  let t := direction f q
  change 0 < u at dp
  change 0 < v at dq
  change 1 + s*t = 0 at h
  have ht : t ≠ 0 := by intro h'; simp [h'] at h
  have ha : a f p = u • unit s := polar _ dp
  have hb : a f q = v • unit t := polar _ dq
  have hn := a_not_opposite hf (q := q) hp
    (div_pos (mul_pos dq (sq_pos_of_ne_zero ht)) dp)
  apply hn
  rw [ha,hb,opposite_unit h,smul_smul,smul_smul]
  congr 1
  field_simp

theorem cont_direction {f : Coeff} (hf : Regular f) {p : Space} (hp : p ≠ 0) :
    ContinuousAt (direction f) p := by
  have h : Continuous (a f) := by unfold a R H hom; fun_prop
  have d : Continuous (fun q => den (a f q)) := by unfold den; fun_prop
  exact h.snd.continuousAt.div d.continuousAt (den_pos hf hp).ne'

private def segment (p q : Space) (t : ℝ) := (1-t) • p + t • q

private theorem segment_ne {p q : Space} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : 0 ≤ dot q p) {t : ℝ} (ht : t ∈ Icc 0 1) : segment p q t ≠ 0 := by
  by_cases he : t = 1
  · simpa [segment,he] using hq
  have hs : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht.2 he)
  have hx : 0 < dot (segment p q t) p := by
    rw [segment,Lyap.dot_add,Lyap.dot_smul,Lyap.dot_smul]
    exact add_pos_of_pos_of_nonneg (mul_pos hs (Lyap.dot_pos hp)) (mul_nonneg ht.1 h)
  intro he'
  simp [he',dot] at hx

private theorem direction_pos' {f : Coeff} (hf : Regular f) {p q : Space}
    (hp : p ≠ 0) (hq : q ≠ 0) (h : 0 ≤ dot q p) :
    0 < 1 + direction f p * direction f q := by
  let s := segment p q
  let W := fun t => 1 + direction f p * direction f (s t)
  have hs : Continuous s := by unfold s segment; fun_prop
  have hw : ContinuousOn W (Icc (0:ℝ) 1) := by
    intro t ht
    have hd := cont_direction hf (segment_ne hp hq h ht)
    exact (continuousAt_const.add
      (continuousAt_const.mul (hd.comp hs.continuousAt))).continuousWithinAt
  have h₀ : 0 ≤ W 0 := by
    simp only [W,s,segment,sub_zero,one_smul,zero_smul,add_zero]
    exact add_nonneg zero_le_one (mul_self_nonneg _)
  by_contra! he
  have h₁ : W 1 ≤ 0 := by simpa [W,s,segment] using he
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' zero_le_one hw ⟨h₁,h₀⟩
  exact direction_neq hf hp (segment_ne hp hq h ht) hz

theorem direction_pos {f : Coeff} (hf : Regular f) {p q : Space}
    (hp : p ≠ 0) (hq : q ≠ 0) : 0 < 1 + direction f p * direction f q := by
  rcases le_total 0 (dot q p) with h | h
  · exact direction_pos' hf hp hq h
  · have h' : 0 ≤ dot (-q) p := by
      rw [show dot (-q) p = -dot q p by simp [dot]; ring]
      exact neg_nonneg.mpr h
    simpa [direction,a,neg] using direction_pos' hf hp (neg_ne_zero.mpr hq) h'

private theorem half_arc (z : Plane) (h : 0 < den z) {m M : ℝ}
    (hlo : m ≤ angle z) (hhi : angle z ≤ M) (hb : 0 < 1 + m*M) :
    0 < 2*z.1 + (m+M)*z.2 := by
  let t := angle z
  let d := den z
  have hc : 0 < 1 + m*M + (t-m)*(M-t) :=
    add_pos_of_pos_of_nonneg hb (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))
  have hp : z = d • unit t := polar z h
  rw [hp]
  change 0 < 2*(d*((1-t^2)/2)) + (m+M)*(d*t)
  rw [show 2*(d*((1-t^2)/2)) + (m+M)*(d*t) =
      d * (1 + m*M + (t-m)*(M-t)) by ring]
  exact mul_pos h hc

private theorem sphere_ne {p : Space} (h : p ∈ Metric.sphere (0:Space) 1) : p ≠ 0 := by
  rintro rfl
  simp at h

private theorem sphere_scale {p : Space} (hp : p ≠ 0) :
    ‖p‖⁻¹ • p ∈ Metric.sphere (0:Space) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp))]
  exact inv_mul_cancel₀ (norm_pos_iff.mpr hp).ne'

theorem positive {f : Coeff} (hf : Regular f) :
    ∃ a b : ℝ, ∀ z : Space, z ≠ 0 → 0 < a * (H f z).1 + b * (H f z).2 := by
  let S := Metric.sphere (0 : Space) 1
  have hc : IsCompact S := isCompact_sphere _ _
  have hs : S.Nonempty := ⟨_,sphere_scale e_ne⟩
  have hd : ContinuousOn (direction f) S :=
    fun p hp => (cont_direction hf (sphere_ne hp)).continuousWithinAt
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hs hd
  obtain ⟨q,hq,hmax⟩ := hc.exists_isMaxOn hs hd
  let k := direction f p + direction f q
  have hk : ∀ z ∈ S, 0 < 2*(a f z).1 + k*(a f z).2 := by
    intro z hz
    exact half_arc (a f z) (den_pos hf (sphere_ne hz)) (hmin hz) (hmax hz)
      (direction_pos hf (sphere_ne hp) (sphere_ne hq))
  let u := H f Lyap.e₁
  refine ⟨2*u.1 - k*u.2,2*u.2+k*u.1,?_⟩
  intro z hz
  let t := ‖z‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hz)
  have h' : 0 < 2*(a f (t • z)).1 + k*(a f (t • z)).2 := hk _ (sphere_scale hz)
  have he : a f (t • z) = t^2 • R u (H f z) := by rw [a,scale,R_scale]
  rw [he] at h'
  change 0 < 2*(t^2*(u.1*(H f z).1+u.2*(H f z).2)) +
    k*(t^2*(u.1*(H f z).2-u.2*(H f z).1)) at h'
  apply (mul_pos_iff_of_pos_left (sq_pos_of_pos ht)).mp
  linarith only [h']

end Chambers.Ternary

theorem Chambers.projection_exists {f : Chambers.Coeff}
    (h : ∀ z : Chambers.Space, z ≠ 0 → Chambers.hom f z.1 z.2 ≠ 0) :
    ∃ a b : ℝ, ∀ z : Chambers.Space, z ≠ 0 →
      0 < a * (Chambers.hom f z.1 z.2).1 + b * (Chambers.hom f z.1 z.2).2 :=
  Chambers.Ternary.positive h

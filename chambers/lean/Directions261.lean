import Signs261
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counting real projective equilibrium directions

A simple angular cubic has either one or three real roots, counting
the horizontal line. The count depends only on its discriminant.
-/
namespace Chambers.Binary
open Set

/-- A projective direction, horizontal or represented by (x,1). -/
def dirEval (a b c d : ℝ) : Option ℝ → ℝ
  | none => a
  | some x => cubic a b c d x 1

def directions (a b c d : ℝ) : Set (Option ℝ) :=
  {s | dirEval a b c d s = 0}

variable {a b c d : ℝ}

/-- Projective oddness also works without any genericity assumption. -/
theorem real_root (ha : a ≠ 0) : ∃ x : ℝ, cubic a b c d x 1 = 0 := by
  let g := fun x => cubic a b c d x (1-x^2)
  have hg : Continuous g := by unfold g cubic; fun_prop
  have h1 : g 1 = a := by unfold g cubic; ring
  have h2 : g (-1) = -a := by unfold g cubic; ring
  have hz : ∃ x, g x = 0 := by
    rcases lt_or_gt_of_ne ha with h|h
    · apply intermediate_value_univ (1 : ℝ) (-1 : ℝ) hg
      rw [h1,h2]
      exact ⟨h.le,neg_nonneg.mpr h.le⟩
    · apply intermediate_value_univ (-1 : ℝ) (1 : ℝ) hg
      rw [h2,h1]
      exact ⟨neg_nonpos.mpr h.le,h.le⟩
  obtain ⟨x,hx⟩ := hz
  let y := 1-x^2
  have hr : cubic a b c d x y = 0 := hx
  have hy : y ≠ 0 := by
    intro hh
    have hh' : x = 0 := by simpa [hh,ha,cubic] using hr
    simp [y,hh'] at hh
  use x/y
  have id : cubic a b c d (x/y) 1 * y^3 = cubic a b c d x y := by
    unfold cubic
    field_simp
  exact (mul_eq_zero.mp (id.trans hr)).resolve_right (pow_ne_zero _ hy)

theorem has_direction (a b c d : ℝ) : (directions a b c d).Nonempty := by
  by_cases h : a = 0
  · exact ⟨none,h⟩
  obtain ⟨x,hx⟩ := real_root (b:=b) (c:=c) (d:=d) h
  exact ⟨some x,hx⟩

theorem two_roots (ha : a ≠ 0) (h : 0 < b^2-4*a*c) :
    ∃ v w : ℝ, v ≠ w ∧ ∀ x : ℝ, (quad a b c x 1 = 0 ↔ x = v ∨ x = w) := by
  let t := Real.sqrt (b^2-4*a*c)
  have ht : t^2 = b^2-4*a*c := Real.sq_sqrt h.le
  have hp : 0 < t := Real.sqrt_pos.mpr h
  have h2 : 2*a ≠ 0 := mul_ne_zero (by norm_num) ha
  refine ⟨(t-b)/(2*a), (-t-b)/(2*a), ?_, ?_⟩
  · intro hr
    have hd : t-b = -t-b := (div_left_inj' h2).mp hr
    linarith only [hp,hd]
  intro x
  have hh : 4*a * quad a b c x 1 = (x*(2*a)-(t-b))*(x*(2*a)-(-t-b)) := by
    unfold quad
    linear_combination ht
  have h4 : 4*a ≠ 0 := mul_ne_zero (by norm_num) ha
  calc
    quad a b c x 1 = 0 ↔ 4*a * quad a b c x 1 = 0 := by simp [h4]
    _ ↔ x = (t-b)/(2*a) ∨ x = (-t-b)/(2*a) := by
      rw [hh,mul_eq_zero,sub_eq_zero,sub_eq_zero,eq_div_iff h2,eq_div_iff h2]

private theorem count_factor {S : Set (Option ℝ)} {z : Option ℝ} {u v w : ℝ}
    (hu : u ≠ 0) (hd : v^2-4*u*w ≠ 0)
    (he : ∀ r, r ∈ S ↔ r = z ∨ ∃ x, r = some x ∧ quad u v w x 1 = 0)
    (hz : ∀ x, quad u v w x 1 = 0 → z ≠ some x) :
    S.encard = if 0 < v^2-4*u*w then 3 else 1 := by
  rcases lt_or_gt_of_ne hd with h|h
  · have hh : S = {z} := by
      ext r
      rw [he,mem_singleton_iff]
      refine ⟨fun hh => ?_,Or.inl⟩
      rcases hh with hs|⟨x,_,hx⟩
      · exact hs
      · exact (no_zero_of_definite (sub_neg.mp h) (.inr one_ne_zero) hx).elim
    rw [hh,encard_singleton,ite_eq_right h.not_gt]
  · rw [ite_eq_left h]
    obtain ⟨x,y,hxy,hh⟩ := two_roots hu h
    apply encard_eq_three.mpr
    refine ⟨z,some x,some y,hz x ((hh x).mpr (.inl rfl)),hz y ((hh y).mpr (.inr rfl)),
      fun h' => hxy (Option.some.inj h'),?_⟩
    ext r
    simp only [he,mem_insert_iff,mem_singleton_iff,hh]
    constructor
    · rintro (hs|⟨t,ht,rfl|rfl⟩)
      · exact .inl hs
      · exact .inr (.inl ht)
      · exact .inr (.inr ht)
    · rintro (hs|hx|hy)
      · exact .inl hs
      · exact .inr ⟨x,hx,.inl rfl⟩
      · exact .inr ⟨y,hy,.inr rfl⟩

theorem directions_encard (h : delta a b c d ≠ 0) :
    (directions a b c d).encard = angularClass a b c d := by
  suffices hh : (directions a b c d).encard = if 0 < delta a b c d then 3 else 1 by
    rw [hh,angularClass]
    split <;> rfl
  by_cases ha : a = 0
  · subst a
    have ht : delta 0 b c d = b^2 * (c^2-4*b*d) := by unfold delta; ring
    have hh := mul_ne_zero_iff.mp (ht ▸ h)
    have hb : b ≠ 0 := by intro hw; simp [hw] at hh
    have hsign : 0 < delta 0 b c d ↔ 0 < c^2-4*b*d := by
      rw [ht,mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hb)]
    simp only [hsign]
    refine count_factor (z:=none) hb hh.2 ?_ ?_
    · intro r
      cases r with
      | none => simp [directions, dirEval]
      | some x => simp [directions,dirEval,cubic,quad]
    · intro x _; simp
  obtain ⟨t,ht⟩ := real_root (b:=b) (c:=c) (d:=d) ha
  let v := b+a*t
  let w := c+v*t
  have hd : d = -w*t := by
    unfold w v
    unfold cubic at ht
    linear_combination ht
  have hf (x : ℝ) : cubic a b c d x 1 = (x-t)*quad a v w x 1 := by
    rw [hd]
    unfold cubic quad w v
    ring
  have hg : delta a b c d = (quad a v w t 1)^2 * (v^2-4*a*w) := by
    rw [hd]
    unfold delta quad w v
    ring
  have hh := mul_ne_zero_iff.mp (hg ▸ h)
  have hs : quad a v w t 1 ≠ 0 := by intro hw; simp [hw] at hh
  have hsign : 0 < delta a b c d ↔ 0 < v^2-4*a*w := by
    rw [hg,mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hs)]
  simp only [hsign]
  refine count_factor (z:=some t) ha hh.2 ?_ ?_
  · intro r
    cases r with
    | none => simp [directions,dirEval,ha]
    | some x => simp [directions,dirEval,hf,sub_eq_zero]
  · intro x hx he
    have ht' := Option.some.inj he
    exact hs (ht' ▸ hx)

/-! If the leading orientation is negative and the resultant is negative,
only the three-root case is possible. Move one real root of the cubic
to the vertical direction by an exact shear. -/

variable {e f : ℝ}

private theorem minors_neg (h : resultant a b c d e f < 0) (ho : orient a b c d e f < 0) :
    a*e-b*d < 0 ∧ b*f-c*e < 0 := by
  have hm : 0 < (a*e-b*d)*(b*f-c*e) :=
    (sq_nonneg _).trans_lt (sub_neg.mp h)
  rcases mul_pos_iff.mp hm with ht|ht
  · unfold orient at ho
    nlinarith only [ht.1,ht.2,ho]
  · exact ht

private theorem neg_vertical (h : resultant a b 0 d e f < 0) (ho : orient a b 0 d e f < 0) :
    0 < delta d (e-a) (f-b) 0 := by
  let q := quad d e f b (-a)
  have hbf : b*f < 0 := by simpa using (minors_neg h ho).2
  have hb : b ≠ 0 := fun h => by simp [h] at hbf
  have hfb : f-b ≠ 0 := by
    intro hh
    rw [sub_eq_zero.mp hh] at hbf
    exact hbf.not_ge (mul_self_nonneg b)
  have hr : f*q < 0 := by
    rw [show f*q = resultant a b 0 d e f by unfold q quad resultant; ring]
    exact h
  have hz : (f-b)*q < 0 := by
    rcases mul_neg_iff.mp hbf with h1|h1 <;>
      rcases mul_neg_iff.mp hr with h2|h2
    · exact (h2.1.not_ge h1.2.le).elim
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr (h1.2.trans h1.1)) h2.2
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr (h1.1.trans h1.2)) h2.2
    · exact (h1.2.not_ge h2.1.le).elim
  have id : b^2*((e-a)^2-4*d*(f-b)) = ((e-a)*b-2*(f-b)*a)^2-4*((f-b)*q) := by
    unfold q quad
    ring
  have hdis : 0 < (e-a)^2-4*d*(f-b) := by
    apply (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hb)).mp
    rw [id]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg (by norm_num) hz).trans_le (sq_nonneg _))
  rw [show delta d (e-a) (f-b) 0 = (f-b)^2*((e-a)^2-4*d*(f-b)) by unfold delta; ring]
  exact mul_pos (sq_pos_of_ne_zero hfb) hdis

private theorem delta_shear (a b c d t : ℝ) :
    delta a (b+3*a*t) (c+2*b*t+3*a*t^2) (d+c*t+b*t^2+a*t^3) = delta a b c d := by
  unfold delta
  ring

theorem positive_delta_of_negative (h : resultant a b c d e f < 0)
    (ho : orient a b c d e f < 0) : 0 < delta d (e-a) (f-b) (-c) := by
  by_cases hd : d = 0
  · subst d
    have heq : delta 0 (e-a) (f-b) (-c) = delta c (b-f) (a-e) 0 := by
      unfold delta
      ring
    have h1 : resultant f e 0 c b a < 0 := by
      rw [show resultant f e 0 c b a = resultant a b c 0 e f by unfold resultant; ring]
      exact h
    have h2 : orient f e 0 c b a < 0 := by
      rw [show orient f e 0 c b a = orient a b c 0 e f by unfold orient; ring]
      exact ho
    rw [heq]
    exact neg_vertical h1 h2
  obtain ⟨t,ht⟩ := real_root (b:=e-a) (c:=f-b) (d:=-c) hd
  let A := a-d*t
  let B := b+2*a*t-e*t-2*d*t^2
  let C := c-(f-b)*t-(e-a)*t^2-d*t^3
  let E := e+2*d*t
  let F := f+e*t+d*t^2
  have hc : C = 0 := by
    unfold C
    unfold cubic at ht
    linear_combination -ht
  have hK : A*E-B*d = a*e-b*d := by unfold A B E; ring
  have hL : A*F-C*d = a*f-c*d+(a*e-b*d)*t := by unfold A C F; ring
  have hM : B*F-C*E = b*f-c*e+2*(a*f-c*d)*t+(a*e-b*d)*t^2 := by unfold B C E F; ring
  have hr : resultant A B C d E F < 0 := by
    rw [show resultant A B C d E F = resultant a b c d e f by
      unfold resultant
      rw [hK,hL,hM]
      ring]
    exact h
  have hk : A*E-B*d < 0 := hK.trans_lt (minors_neg h ho).1
  have hm : B*F-C*E < 0 := by
    have hp : 0 < (A*E-B*d)*(B*F-C*E) := (sq_nonneg _).trans_lt (sub_neg.mp hr)
    rcases mul_pos_iff.mp hp with ht'|ht'
    · exact (hk.not_ge ht'.1.le).elim
    · exact ht'.2
  have hq : orient A B C d E F < 0 := by
    unfold orient
    nlinarith only [hk,hm]
  have heq : delta d (E-A) (F-B) (-C) = delta d (e-a) (f-b) (-c) := by
    rw [show E-A = e-a+3*d*t by unfold E A; ring,
      show F-B = f-b+2*(e-a)*t+3*d*t^2 by unfold F B; ring,
      show -C = -c+(f-b)*t+(e-a)*t^2+d*t^3 by unfold C; ring]
    apply delta_shear
  rw [hc] at hr hq
  rw [← heq,hc,neg_zero]
  exact neg_vertical hr hq

end Chambers.Binary

namespace Chambers
open Set

def dirs (f : Coeff) : Set (Option ℝ) :=
  {s | ang f (s.elim (1,0) fun x => (x,1)) = 0}

theorem dirs_eq (f : Coeff) :
    dirs f = Binary.directions (f 9) (f 10-f 3) (f 11-f 4) (-f 5) := by
  ext r
  cases r with
  | none => simp [dirs,Binary.directions,Binary.dirEval,ang,hom]
  | some x => simp [dirs,Binary.directions,Binary.dirEval,ang_cubic]

theorem count_dirs {f : Coeff} (hf : delta f ≠ 0) : (dirs f).encard = angularTag f := by
  rw [dirs_eq]
  exact Binary.directions_encard hf

theorem count_dirs_invariant {a b : ↥U} (h : ConnectedComponents.mk a = ConnectedComponents.mk b) :
    (dirs a).encard = (dirs b).encard := by
  rw [count_dirs (delta_ne_zero a.property), count_dirs (delta_ne_zero b.property), (tags_eq h).1]

theorem negative_delta_pos (f : Coeff) (h : leadingTag f = -2) : 0 < delta f := by
  unfold leadingTag Binary.leadingClass at h
  split at h
  · split at h
    · apply Binary.positive_delta_of_negative <;> assumption
    · norm_num at h
  · norm_num at h

theorem three_of_negative (f : Coeff) (h : leadingTag f = -2) : (dirs f).encard = 3 := by
  have hp := negative_delta_pos f h
  rw [count_dirs hp.ne']
  change ((if 0 < delta f then 3 else 1 : ℕ) : ℕ∞) = 3
  rw [ite_eq_left hp]
  rfl

end Chambers

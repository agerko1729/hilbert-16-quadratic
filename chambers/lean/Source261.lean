import NodeCount261

/-!
# The unique-source algebraic locus

A turn fixes the affine zero set and the two angular tags. Its
pointwise wedge has a prescribed sign relative to the initial
focus. These statements involve no trajectory or return-map claims.
-/
open Set
noncomputable section
namespace Chambers.Node
open Chambers.Affine

def Source (f : Coeff) (p : Plane) : Prop :=
  vel f p = 0 ∧ 0 < det f p ∧ 0 < tr f p ∧
    ∀ q, vel f q = 0 → q ≠ p → det f q < 0

def Focus (A : Matrix2) : Prop := (trace A)^2 < 4*determinant A

theorem At.source {f : Coeff} {p : Plane} (h : At f p) : Source f p :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩

theorem Source.node {f : Coeff} {p : Plane} (h : Source f p) (hx : ¬ Focus (jac f p)) : At f p := by
  unfold Focus at hx
  rw [determinant_jac,trace_jac,not_lt] at hx
  exact ⟨h.1,h.2.1,h.2.2.1,hx,h.2.2.2⟩

theorem Source.simple {f : Coeff} {p : Plane} (h : Source f p) : SimpleZeros f := by
  intro z hz
  by_cases he : z = p
  · rw [he]; exact h.2.1.ne'
  · exact (h.2.2.2 z hz he).ne

theorem Source.tag {f : Coeff} {p : Plane} (h : Source f p) (hl : LeadingRegular f) :
    leadingTag f = -2 ∨ leadingTag f = 0 := by
  have hs : (Zeros.saddles f).Finite :=
    (Zeros.finite hl h.simple).subset (fun _ hh => hh.1)
  have he : zeros f = insert p (Zeros.saddles f) := by
    ext z
    change vel f z = 0 ↔ z = p ∨ vel f z = 0 ∧ det f z < 0
    constructor
    · intro hz
      by_cases he : z = p
      · exact .inl he
      · exact .inr ⟨hz,h.2.2.2 z hz he⟩
    · rintro (rfl|hh)
      · exact h.1
      · exact hh.1
  have hp : p ∉ Zeros.saddles f := fun hd => hd.2.not_gt h.2.1
  have hi := (Zeros.index_sum hl h.simple).2
  rw [he,ncard_insert_of_notMem hp hs] at hi
  have := leadingTag_cases f
  omega

theorem Source.goodFinite {f : Coeff} {p : Plane} (h : Source f p) : ¬ badFinite f := by
  rintro ⟨z,hz,hd|⟨hd,ht⟩⟩
  · exact h.simple z hz hd
  by_cases he : z = p
  · exact h.2.2.1.ne' (he ▸ ht)
  · exact (h.2.2.2 z hz he).not_gt hd

theorem Focus.offdiag {A : Matrix2} (h : Focus A) : A.1.2*A.2.1 < 0 := by
  unfold Focus trace determinant wedge at h
  nlinarith only [h,sq_nonneg (A.1.1-A.2.2)]

theorem Focus.sign {A : Matrix2} (h : Focus A) {e : Plane} (he : e ≠ 0) :
    0 < A.1.2*wedge e (act A e) := by
  have hn := left_ne_zero_of_mul h.offdiag.ne
  by_cases hy : e.2 = 0
  · have hx : e.1 ≠ 0 := fun hh => he (Prod.ext hh hy)
    unfold wedge act
    rw [hy]
    nlinarith only [sq_pos_of_ne_zero (mul_ne_zero hn hx)]
  have hu := mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero hy)
  unfold trace determinant wedge at hu
  unfold wedge act
  nlinarith only [hu,sq_nonneg (2*A.1.2*e.1-(A.1.1-A.2.2)*e.2)]

theorem left_id (f : Coeff) : leftPair f Id2 = f := by
  apply pair_inj
  funext z
  rw [leftPair_spec,act_id]

theorem jac_left (f : Coeff) (A : Matrix2) (p : Plane) :
    jac (leftPair f A) p = compose A (jac f p) := by
  apply act_ext
  intro v
  rw [act_comp,central,central,act_scale,act_sub,SaddleForm.vel_left,SaddleForm.vel_left]

theorem left_zeros {A : Matrix2} (h : determinant A ≠ 0) (f : Coeff) :
    zeros (leftPair f A) = zeros f := by
  ext z
  change vel (leftPair f A) z = 0 ↔ vel f z = 0
  rw [SaddleForm.vel_left]
  exact ⟨fun he => by rw [←inv_act A (vel f z) h,he,act_zero],fun he => by rw [he,act_zero]⟩

theorem left_regular {A : Matrix2} {f : Coeff} (ha : determinant A ≠ 0) (hl : LeadingRegular f) :
    LeadingRegular (leftPair f A) := by
  intro q hq
  rw [SaddleForm.left_spec]
  exact SaddleForm.nonzero_act ha (hl q hq)

theorem left_tag {A : Matrix2} (ha : 0 < determinant A) (f : Coeff) :
    leadingTag (leftPair f A) = leadingTag f := by
  have hneg : leadingTag (leftPair f A) = -2 ↔ leadingTag f = -2 := by
    simp only [SaddleForm.neg_iff,SaddleForm.left_deriv,mul_neg_iff,ha,ha.not_gt,
      true_and,false_and,or_false]
  have hpos : leadingTag (leftPair f A) = 2 ↔ leadingTag f = 2 := by
    simp only [positive_definite,FourCycles.Field.positiveDefinite,←SaddleForm.at_zero,SaddleForm.left_deriv,mul_pos_iff_of_pos_left ha]
  have := leadingTag_cases (leftPair f A)
  have := leadingTag_cases f
  omega

theorem Source.left {f : Coeff} {p : Plane} (h : Source f p) {A : Matrix2}
    (ha : 0 < determinant A) (ht : 0 < trace (compose A (jac f p))) :
    Source (leftPair f A) p := by
  refine ⟨by rw [SaddleForm.vel_left,h.1,act_zero],?_,?_,?_⟩
  · rw [SaddleForm.det_left]; exact mul_pos ha h.2.1
  · rw [←trace_jac,jac_left]; exact ht
  · intro q hq hn
    have hh : q ∈ zeros (leftPair f A) := hq
    rw [left_zeros ha.ne'] at hh
    rw [SaddleForm.det_left]
    exact mul_neg_of_pos_of_neg ha (h.2.2.2 q hh hn)

def turnRegion (f : Coeff) (p : Plane) : Set Coeff :=
  {g | ¬badInfinity g ∧ Source g p ∧ zeros g = zeros f ∧
    leadingTag g = leadingTag f ∧ angularTag g = angularTag f ∧
    (Focus (jac g p) → 0 < (jac f p).1.2 * (jac g p).1.2) ∧
    ∀ z, 0 ≤ (jac f p).1.2 * wedge (vel g z) (vel f z)}

theorem turn_left {f : Coeff} {p : Plane} (h : Source f p) {A : Matrix2}
    (ha : 0 < determinant A) (ht : 0 < trace (compose A (jac f p)))
    (hi : ¬badInfinity (leftPair f A)) (hn : angularTag (leftPair f A) = angularTag f)
    (hx : Focus (compose A (jac f p)) → 0 < (jac f p).1.2 * (compose A (jac f p)).1.2)
    (hw : ∀ z, 0 ≤ (jac f p).1.2*wedge (act A z) z) :
    leftPair f A ∈ turnRegion f p := by
  refine ⟨hi,h.left ha ht,left_zeros ha.ne' f,left_tag ha f,hn,by rwa [jac_left],?_⟩
  intro z
  rw [SaddleForm.vel_left]
  exact hw _

end Chambers.Node

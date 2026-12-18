/- Adapted from review/anc/ChamberBautinBands.lean
in the accompanying chamber development. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic subdivision of the canonical Bautin plane.
The three excluded curves represent two cubic discriminants
and the resultant of the two velocity quadratics. -/
open Set
noncomputable section
namespace Chambers.BautinBands

abbrev Plane := ℝ × ℝ
def T (a b : ℝ) := (a-1)*(a-2)+b^2
def A (t : ℝ) := 1-9*t-27*t^2
def F (t : ℝ) := 2+t-t^2
def J (t : ℝ) := 1+7*t/2-2*t^2
def l (t : ℝ) := 3/2-Real.sqrt (t+1/4)
def r (t : ℝ) := 3/2+Real.sqrt (t+1/4)

/-- Discriminant of a binary cubic in descending powers of x. -/
def disc (a b c d : ℝ) := b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d
def angular (a b : ℝ) := disc b (5-3*a) (-3*b) (a-1)
def radial (a b : ℝ) := disc a (3*b) (3*(2-a)) (-b)
def resultant (a b : ℝ) :=
  (a*(-b)-(1-a)*b)^2 - (a*(5-2*a)-2*b*b)*(2*b*(-b)-(1-a)*(5-2*a))

theorem tests (a b : ℝ) :
    angular a b = 4*(a-A (T a b)) ∧ radial a b = 108*(a-F (T a b)) ∧
      resultant a b = -2*(a-J (T a b)) := by
  unfold angular radial disc resultant T A F J
  constructor
  · ring
  constructor <;> ring

/-- These conditions are algebraic. No dynamical sufficiency is assumed. -/
def canonical : Set Plane := {z | 0 < z.2*T z.1 z.2 ∧ angular z.1 z.2 ≠ 0 ∧
  radial z.1 z.2 ≠ 0 ∧ resultant z.1 z.2 ≠ 0}

def admissible : Set Plane := {x | -1/4 < x.1 ∧ x.1 ≠ 0 ∧ l x.1 < x.2 ∧ x.2 < r x.1 ∧
  x.2 ≠ A x.1 ∧ x.2 ≠ F x.1 ∧ x.2 ≠ J x.1}

variable {t a : ℝ}

theorem limits (h : -1/4<t) : l t < 3/2 ∧ 3/2 < r t := by
  have hp := Real.sqrt_pos.mpr (show 0<t+1/4 by linarith)
  unfold l r
  constructor <;> linarith

theorem product (h : -1/4 ≤ t) (W : ℝ) : (W-l t)*(W-r t) = (W-1)*(W-2)-t := by
  unfold l r
  linear_combination -(Real.sq_sqrt (show 0 ≤ t+1/4 by linarith))

theorem products (h : -1/4 ≤ t) :
    (A t-l t)*(A t-r t)=t*(9*t+2)^3 ∧
    (F t-l t)*(F t-r t)=t^3*(t-2) ∧
    (J t-l t)*(J t-r t)=t*(t-2)*(4*t-3)^2/4 := by
  simp only [product h,A,F,J]
  constructor
  · ring
  constructor <;> ring

theorem differences (t : ℝ) : F t-J t=(t-2)*(2*t-1)/2 ∧ J t-A t=25*t*(2*t+1)/2 := by
  unfold F J A
  constructor <;> ring

theorem exceptional :
    A (-2/9)=r (-2/9) ∧ F (1/2)=J (1/2) ∧ J (3/4)=r (3/4) ∧
      F 2=l 2 ∧ J 2=l 2 := by
  have h₁ : Real.sqrt (1/36)=1/6 := by
    rw [show (1:ℝ)/36=(1/6)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have h₂ : Real.sqrt (9/4)=3/2 := by
    rw [show (9:ℝ)/4=(3/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [A,F,J,r,l,h₁,h₂]

private theorem between (h : -1/4<t) {z : ℝ} (hn : (z-l t)*(z-r t)<0) :
    l t<z ∧ z<r t := by
  rcases mul_neg_iff.mp hn with hh|hh
  · exact ⟨sub_pos.mp hh.1,sub_neg.mp hh.2⟩
  exact ((limits h).1.trans (limits h).2).not_gt ((sub_pos.mp hh.2).trans (sub_neg.mp hh.1)) |>.elim

private theorem below (h : -1/4<t) {z : ℝ} (hm : z ≤ 3/2) (hp : 0<(z-l t)*(z-r t)) :
    z < l t := by
  exact sub_neg.mp (neg_of_mul_pos_left hp (sub_nonpos.mpr (hm.trans (limits h).2.le)))

private theorem above (h : -1/4<t) {z : ℝ} (hm : 3/2 ≤ z) (hp : 0<(z-l t)*(z-r t)) :
    r t < z := by
  exact sub_pos.mp (pos_of_mul_pos_right hp (sub_nonneg.mpr ((limits h).1.le.trans hm)))

theorem negative (h : -1/4<t) (ht : t<0) :
    J t<l t ∧ r t<F t ∧ l t<A t ∧ (A t<r t ↔ -2/9<t) := by
  obtain ⟨ha,hf,hj⟩ := products h.le
  have hu : t-2<0 := by linarith
  have hv : 4*t-3 ≠ 0 := by linarith
  refine ⟨below h (by unfold J; nlinarith) ?_,above h (by unfold F; nlinarith) ?_,?_⟩
  · rw [hj]
    exact div_pos (mul_pos (mul_pos_of_neg_of_neg ht hu) (sq_pos_of_ne_zero hv)) (by norm_num)
  · rw [hf]
    exact mul_pos_of_neg_of_neg ((by decide : Odd 3).pow_neg ht) hu
  rcases lt_trichotomy t (-2/9) with hn|rfl|hp
  · have hm : 3/2 ≤ A t := by unfold A; nlinarith
    have he : r t < A t := by
      apply above h hm
      rw [ha]
      exact mul_pos_of_neg_of_neg ht ((by decide : Odd 3).pow_neg (by linarith))
    exact ⟨(limits h).1.trans_le hm,iff_of_false he.not_gt hn.not_gt⟩
  · rw [exceptional.1]
    exact ⟨(limits h).1.trans (limits h).2,iff_of_false (lt_irrefl _) (lt_irrefl _)⟩
  obtain ⟨hl,hr⟩ := between h (show (A t-l t)*(A t-r t)<0 by
    rw [ha];exact mul_neg_of_neg_of_pos ht (pow_pos (by linarith) _))
  exact ⟨hl,iff_of_true hr hp⟩

theorem positive (ht : 0<t) : A t<l t := by
  have h : -1/4<t := by linarith
  apply below h (by unfold A; nlinarith)
  rw [(products h.le).1]
  positivity

theorem middle (ht : 0<t) (hu : t<2) :
    l t<F t ∧ F t<r t ∧ l t<J t ∧ J t≤r t ∧ (J t<r t ↔ t≠3/4) := by
  have h : -1/4<t := by linarith
  obtain ⟨_,hf,hj⟩ := products h.le
  obtain ⟨hl,hr⟩ := between h (show (F t-l t)*(F t-r t)<0 by
    rw [hf];exact mul_neg_of_pos_of_neg (pow_pos ht _) (sub_neg.mpr hu))
  refine ⟨hl,hr,?_⟩
  by_cases he : t=3/4
  · subst t
    rw [exceptional.2.2.1]
    exact ⟨(limits h).1.trans (limits h).2,le_rfl,iff_of_false (lt_irrefl _) (not_not_intro rfl)⟩
  have hv : 4*t-3 ≠ 0 := by intro eq; apply he; linarith
  obtain ⟨hj₁,hj₂⟩ := between h (show (J t-l t)*(J t-r t)<0 by
    rw [hj]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht (sub_neg.mpr hu))
      (sq_pos_of_ne_zero hv)) (by norm_num))
  exact ⟨hj₁,hj₂.le,iff_of_true hj₂ he⟩

theorem high (ht : 2 ≤ t) : F t≤l t ∧ J t≤l t := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ⟨exceptional.2.2.2.1.le,exceptional.2.2.2.2.le⟩
  have h : -1/4<t := by linarith
  obtain ⟨_,hf,hj⟩ := products h.le
  have hu : 0<t-2 := sub_pos.mpr ht
  have hv : 0<4*t-3 := by linarith
  have hw : 0<t := by linarith
  exact ⟨(below h (by unfold F; nlinarith) (by rw [hf]; positivity)).le,
         (below h (by unfold J; nlinarith) (by rw [hj]; positivity)).le⟩

theorem ordering (ht : t<2) :
    (J t<F t ↔ t<1/2) ∧ (F t<J t ↔ 1/2<t) := by
  have h := (differences t).1
  constructor <;> constructor <;> intro he <;> nlinarith

inductive Row | one | two | three | four | five | six | seven deriving DecidableEq

instance : Fintype Row := ⟨{.one,.two,.three,.four,.five,.six,.seven},by intro i; cases i <;> simp⟩

theorem count : Fintype.card Row = 7 := by decide

/-- The horizontal coordinate is t, the vertical coordinate is a. -/
def base : Row → Set ℝ
  | .one => Ioo (-1/4) 0
  | .two => Ioo (-2/9) 0
  | .three => Ioo 0 2
  | .four => Ioo 0 (1/2)
  | .five => Ioo (1/2) 2
  | .six => Ioo 0 (3/4)
  | .seven => Ioi (3/4)

def bottom (i : Row) (t : ℝ) :=
  match i with
  | .one | .three => l t
  | .two => max (l t) (A t)
  | .four => max (l t) (J t)
  | .five => max (l t) (F t)
  | .six | .seven => max (l t) (max (J t) (F t))

def top (i : Row) (t : ℝ) :=
  match i with
  | .one => min (r t) (A t)
  | .two | .six | .seven => r t
  | .three => min (r t) (min (J t) (F t))
  | .four => min (r t) (F t)
  | .five => min (r t) (J t)

def band (i : Row) : Set Plane := {x | x.1 ∈ base i ∧ x.2 ∈ Ioo (bottom i x.1) (top i x.1)}

def row (t a : ℝ) : Row :=
  if t<0 then if a<A t then .one else .two
  else if a<F t then if a<J t then .three else .four
  else if a<J t then .five
  else if t<3/4 then .six else .seven

theorem exceptional_rows (i : Row) :
    (-2/9 ∈ base i ↔ i=.one) ∧ (1/2 ∈ base i ↔ i=.three ∨ i=.six) ∧
    (3/4 ∈ base i ↔ i=.three ∨ i=.five) ∧ (2 ∈ base i ↔ i=.seven) := by
  cases i <;> norm_num [base]

theorem base_range (i : Row) (ht : t ∈ base i) : -1/4<t ∧ t≠0 := by
  cases i <;> simp only [base,mem_Ioo,mem_Ioi] at ht <;> constructor <;> linarith

private theorem over_both (ht : 0<t) (hu : t≠3/4) : max (J t) (F t)<r t := by
  rcases lt_or_ge t 2 with h|h
  · obtain ⟨_,hf,_,_,hj⟩ := middle ht h
    exact max_lt (hj.mpr hu) hf
  obtain ⟨hl,hr⟩ := limits (show -1/4<t by linarith)
  exact (max_le (high h).2 (high h).1).trans_lt (hl.trans hr)

theorem width (i : Row) (ht : t ∈ base i) : bottom i t < top i t := by
  have hb := (base_range i ht).1
  have h := (limits hb).1.trans (limits hb).2
  cases i
  · exact lt_min h (negative hb ht.2).2.2.1
  · exact max_lt h ((negative hb ht.2).2.2.2.mpr ht.1)
  · obtain ⟨hf,_,hj,_⟩ := middle ht.1 ht.2
    exact lt_min h (lt_min hj hf)
  · have hu : t<2 := ht.2.trans (by norm_num)
    obtain ⟨hf,hfr,_⟩ := middle ht.1 hu
    have hj := (ordering hu).1.mpr ht.2
    exact max_lt (lt_min h hf) (lt_min (hj.trans hfr) hj)
  · have hu : 0<t := lt_trans (by norm_num) ht.1
    obtain ⟨_,hfr,hj,_⟩ := middle hu ht.2
    exact max_lt (lt_min h hj) (lt_min hfr ((ordering ht.2).2.mpr ht.1))
  · exact max_lt h (over_both ht.1 ht.2.ne)
  exact max_lt h (over_both (lt_trans (by norm_num) ht) (ne_of_gt ht))

theorem projection (i : Row) : Prod.fst '' band i = base i := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.1
  intro ht
  obtain ⟨a,ha,hb⟩ := exists_between (width i ht)
  exact ⟨(t,a),⟨ht,ha,hb⟩,rfl⟩

/-- The sign tests pick a unique row on the admissible plane. -/
theorem covered (h : (t,a) ∈ admissible) : (t,a) ∈ band (row t a) := by
  obtain ⟨h₀,hn,hl,hr,ha,hf,hj⟩ := h
  rcases lt_or_gt_of_ne hn with ht|ht
  · rcases lt_or_gt_of_ne ha with hA|hA
    · rw [row,ite_eq_left ht,ite_eq_left hA]
      exact ⟨⟨h₀,ht⟩,hl,lt_min hr hA⟩
    rw [row,ite_eq_left ht,ite_eq_right hA.not_gt]
    exact ⟨⟨(negative h₀ ht).2.2.2.mp (hA.trans hr),ht⟩,max_lt hl hA,hr⟩
  rw [row,ite_eq_right ht.not_gt]
  rcases lt_or_gt_of_ne hf with hF|hF
  · have hu : t<2 := lt_of_not_ge fun h₂ => (hl.trans hF).not_ge (high h₂).1
    rcases lt_or_gt_of_ne hj with hJ|hJ
    · rw [ite_eq_left hF,ite_eq_left hJ]
      exact ⟨⟨ht,hu⟩,hl,lt_min hr (lt_min hJ hF)⟩
    rw [ite_eq_left hF,ite_eq_right hJ.not_gt]
    exact ⟨⟨ht,(ordering hu).1.mp (hJ.trans hF)⟩,max_lt hl hJ,lt_min hr hF⟩
  rcases lt_or_gt_of_ne hj with hJ|hJ
  · have hu : t<2 := lt_of_not_ge fun h₂ => (hl.trans hJ).not_ge (high h₂).2
    rw [ite_eq_right hF.not_gt,ite_eq_left hJ]
    exact ⟨⟨(ordering hu).2.mp (hF.trans hJ),hu⟩,max_lt hl hF,lt_min hr hJ⟩
  have he : t≠3/4 := by
    intro he
    have hw := hJ.trans hr
    rw [he,exceptional.2.2.1] at hw
    exact lt_irrefl _ hw
  rw [ite_eq_right hF.not_gt,ite_eq_right hJ.not_gt]
  rcases lt_or_gt_of_ne he with hu|hu
  · rw [ite_eq_left hu]
    exact ⟨⟨ht,hu⟩,max_lt hl (max_lt hJ hF),hr⟩
  rw [ite_eq_right hu.not_gt]
  exact ⟨hu,max_lt hl (max_lt hJ hF),hr⟩

theorem band_iff (i : Row) :
    (t,a) ∈ band i ↔ (t,a) ∈ admissible ∧ row t a = i := by
  constructor
  · intro h
    obtain ⟨h₀,h₁⟩ := base_range i h.1
    have hn : t<0 → J t<l t ∧ r t<F t := fun ht => ⟨(negative h₀ ht).1,(negative h₀ ht).2.1⟩
    have hp : 0<t → A t<l t := positive
    cases i <;> simp only [band,base,bottom,top,mem_ofPred_eq,mem_Ioo,mem_Ioi,max_lt_iff,lt_min_iff] at h
    all_goals simp only [admissible,mem_ofPred_eq,row]
    all_goals grind
  rintro ⟨h,rfl⟩
  exact covered h

theorem classification (x : Plane) : x ∈ admissible ↔ ∃! i, x ∈ band i := by
  obtain ⟨t,a⟩ := x
  constructor
  · exact fun h => ⟨row t a,covered h,fun j hj => ((band_iff j).mp hj).2.symm⟩
  rintro ⟨i,hi,_⟩
  exact ((band_iff i).mp hi).1

theorem disjoint {i j : Row} (h : i ≠ j) : Disjoint (band i) (band j) := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨t,a⟩ hi hj
  exact h (((band_iff i).mp hi).2.symm.trans ((band_iff j).mp hj).2)

def chart (z : Plane) : Plane := (T z.1 z.2, z.1)
def lift (x : Plane) : Plane := (x.2, x.1 * Real.sqrt ((x.1-(x.2-1)*(x.2-2))/x.1^2))
def canonicalBand (i : Row) : Set Plane := {z | 0 < z.2*T z.1 z.2 ∧ chart z ∈ band i}

theorem canonical_iff (z : Plane) :
    z ∈ canonical ↔ 0 < z.2*T z.1 z.2 ∧ chart z ∈ admissible := by
  obtain ⟨a,b⟩ := z
  obtain ⟨h₁,h₂,h₃⟩ := tests a b
  simp only [canonical,chart,admissible,mem_ofPred_eq,h₁,h₂,h₃]
  refine and_congr_right fun h => ?_
  have ht : T a b ≠ 0 := right_ne_zero_of_mul h.ne'
  have hb : b ≠ 0 := left_ne_zero_of_mul h.ne'
  have hr : -1/4<T a b := by unfold T; nlinarith only [sq_pos_of_ne_zero hb,sq_nonneg (a-3/2)]
  have hp : (a-l (T a b))*(a-r (T a b)) < 0 := by
    rw [product hr.le]
    unfold T
    linarith only [sq_pos_of_ne_zero hb]
  obtain ⟨hl,hu⟩ := between hr hp
  simp [ht,hr,hl,hu,sub_eq_zero]

theorem lift_chart {z : Plane} (h : z ∈ canonical) : lift (chart z) = z := by
  obtain ⟨a,b⟩ := z
  have he : 0 < b*T a b := h.1
  have hr : 0 ≤ b/T a b := (div_pos_iff.mpr (mul_pos_iff.mp he)).le
  have hv : T a b-(a-1)*(a-2)=b^2 := by unfold T; ring
  simp only [lift,chart,hv,←div_pow,Real.sqrt_sq hr,mul_div_cancel₀ _ (right_ne_zero_of_mul he.ne')]

theorem chart_lift {x : Plane} (h : x ∈ admissible) : chart (lift x) = x ∧ lift x ∈ canonical := by
  obtain ⟨t,a⟩ := x
  have h₁ : (a-l t)*(a-r t)<0 := mul_neg_of_pos_of_neg (sub_pos.mpr h.2.2.1) (sub_neg.mpr h.2.2.2.1)
  rw [product h.1.le] at h₁
  let w := (t-(a-1)*(a-2))/t^2
  have ht := sq_pos_of_ne_zero h.2.1
  have hw : 0<w := div_pos (by linarith) ht
  have he : T a (t*Real.sqrt w)=t := by
    rw [T,mul_pow,Real.sq_sqrt hw.le,show t^2*w=t-(a-1)*(a-2) from mul_div_cancel₀ _ ht.ne']
    ring
  have hc : chart (lift (t,a))=(t,a) := Prod.ext he rfl
  refine ⟨hc,(canonical_iff _).mpr ⟨?_,hc.symm ▸ h⟩⟩
  change 0<t*Real.sqrt w*T a (t*Real.sqrt w)
  rw [he,mul_right_comm,←pow_two]
  exact mul_pos ht (Real.sqrt_pos.mpr hw)

theorem canonicalBand_iff (z : Plane) (i : Row) :
    z ∈ canonicalBand i ↔ z ∈ canonical ∧ row (T z.1 z.2) z.1 = i := by
  simp only [canonicalBand,mem_ofPred_eq,canonical_iff,chart,band_iff,and_assoc]

theorem canonical_classification (z : Plane) : z ∈ canonical ↔ ∃! i, z ∈ canonicalBand i := by
  constructor
  · exact fun h => ⟨_,(canonicalBand_iff _ _).mpr ⟨h,rfl⟩,
      fun j hj => ((canonicalBand_iff _ _).mp hj).2.symm⟩
  rintro ⟨_,hi,_⟩
  exact ((canonicalBand_iff _ _).mp hi).1

theorem canonical_chart (i : Row) : chart '' canonicalBand i = band i := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact hz.2
  intro x hx
  obtain ⟨he,hl⟩ := chart_lift ((band_iff i).mp hx).1
  exact ⟨lift x,⟨hl.1,he.symm ▸ hx⟩,he⟩

theorem canonical_projection (i : Row) :
    (fun z : Plane => T z.1 z.2) '' canonicalBand i = base i := by
  change (Prod.fst ∘ chart) '' canonicalBand i = _
  rw [image_comp,canonical_chart,projection]

/-- Entries computed by the algebraic index and binary-discriminant
rules. This calculation does not assert the dynamical index rules. -/
def signature (z : Plane) : ℤ × ℤ × ℤ :=
  let total : ℤ := if 0 < radial z.1 z.2 then 4 else 2
  let degree : ℤ := if 0 < resultant z.1 z.2 then 0 else if T z.1 z.2 < 3/4 then 2 else -2
  ((total+degree)/2,(total-degree)/2,if 0 < angular z.1 z.2 then 3 else 1)

def table : Row → ℤ × ℤ × ℤ
  | .one => (2,0,1)
  | .two | .four => (2,0,3)
  | .three => (1,1,3)
  | .five => (2,2,3)
  | .six => (3,1,3)
  | .seven => (1,3,3)

theorem signature_eq {i : Row} {z : Plane} (hz : z ∈ canonicalBand i) : signature z = table i := by
  obtain ⟨hA,hF,hJ⟩ := tests z.1 z.2
  have h := hz.2
  have h₀ := (base_range i h.1).1
  let t := T z.1 z.2
  have hn : t<0 → J t<l t ∧ r t<F t := fun ht => ⟨(negative h₀ ht).1,(negative h₀ ht).2.1⟩
  have hp : 0<t → A t<l t := positive
  simp only [signature,hA,hF,hJ]
  cases i <;> simp only [chart,band,base,bottom,top,mem_ofPred_eq,mem_Ioo,mem_Ioi,max_lt_iff,lt_min_iff] at h
  all_goals simp only [table]
  all_goals grind

def plant (x y : ℝ) : Plane :=
  (y*(9*x^2*y-3*x^2+y^3+y^2)/(x^2+y^2)^2, -x*(5*x^2*y-x^2-3*y^3+3*y^2)/(x^2+y^2)^2)

def sample : Row → Plane
  | .one => (3/2,-1/4)
  | .two => plant (-4) 34
  | .three => (1,1)
  | .four => plant 4 8
  | .five => plant (-3) 3
  | .six => plant (-3) 4
  | .seven => (3,1)

theorem sample_mem (i : Row) : sample i ∈ canonicalBand i := by
  rw [canonicalBand_iff]
  cases i <;> norm_num [sample,plant,canonical,row,T,A,F,J,angular,radial,disc,resultant]
end Chambers.BautinBands


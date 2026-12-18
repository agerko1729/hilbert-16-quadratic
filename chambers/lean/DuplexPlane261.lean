/- From the ancillary file ChamberDoublePlane.lean of the pinned 9c777af1 release. -/
/- Components of the algebraic locus of two simultaneous weak foci.
No properties of the exterior flow are assumed. -/
import DuplexStrip261
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set
open scoped Topology
noncomputable section
namespace ChamberDoublePlane

abbrev Point := ℝ × ℝ × ℝ
def E (x : Point) := x.2.1^2 + 4*(x.1-1)*x.2.2
def J (x : Point) := x.2.1^2 + x.1^2*x.2.2
def K (x : Point) := -4*(x.1+x.2.2)^3-27*x.2.1^2

def canonical : Set Point := {x | 1 < x.1 ∧ 0 < (2*x.2.2-x.1)*x.2.1 ∧
  E x ≠ 0 ∧ J x ≠ 0 ∧ K x ≠ 0}

inductive Row | low | left | right | high deriving DecidableEq
instance : Fintype Row := ⟨{.low,.left,.right,.high},by intro i; cases i <;> decide⟩
abbrev Label := Option (Row × Bool)
theorem count : Fintype.card Label = 9 := by decide

def axis : Row → Set ℝ
  | .low | .high => Ioi 1
  | .left => Ioo 1 2
  | .right => Ioi 2

def Esign : Row → Bool | .low => false | _ => true
def Jsign : Row → Bool | .high => true | _ => false
def signed : Bool → ℝ → Prop
  | true, x => 0 < x
  | false, x => x < 0

def row (i : Row) (a e j : ℝ) :=
  a ∈ axis i ∧ signed (Esign i) e ∧ signed (Jsign i) j

def band : Label → Set Point
  | none => {x | 1 < x.1 ∧ 0 < x.2.1 ∧ x.1 < 2*x.2.2}
  | some (i,h) => {x | row i x.1 (E x) (J x) ∧ x.2.1 < 0 ∧
      2*x.2.2 < x.1 ∧ signed h (K x)}

variable {x : Point} {a e j : ℝ}

private theorem axis_lower {i : Row} (h : a ∈ axis i) : 1 < a := by
  cases i <;> simp only [axis,mem_Ioi,mem_Ioo] at h
  all_goals grind

private theorem signs {h : Bool} {u : ℝ} (hu : signed h u) : u ≠ 0 := by
  cases h
  · exact ne_of_lt hu
  exact ne_of_gt hu

private theorem same_sign {h k : Bool} {u : ℝ} (hu : signed h u) (hv : signed k u) : h=k := by
  cases h <;> cases k <;> simp only [signed] at hu hv <;> grind

private theorem same_row {i l : Row} (hi : row i a e j) (hl : row l a e j) : i=l := by
  have he := same_sign hi.2.1 hl.2.1
  have hj := same_sign hi.2.2 hl.2.2
  have hu := hi.1
  have hv := hl.1
  cases i <;> cases l <;> first
    | rfl
    | contradiction
    | simp only [axis,mem_Ioi,mem_Ioo] at hu hv; grind

private theorem rows (ha : 1 < x.1) (he : E x ≠ 0) (hj : J x ≠ 0) :
    ∃ i, row i x.1 (E x) (J x) := by
  rcases lt_or_gt_of_ne he with h | h
  · have hc : x.2.2 < 0 := by
      by_contra! hn
      have hh : 0 ≤ E x := by unfold E; positivity
      exact h.not_ge hh
    have hh : J x ≤ E x := by
      have ht := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x.1-2)) hc.le
      unfold E J
      nlinarith only [ht]
    exact ⟨.low,ha,h,hh.trans_lt h⟩
  rcases lt_or_gt_of_ne hj with u | u
  · rcases lt_trichotomy x.1 2 with l|m|n
    · exact ⟨.left,⟨ha,l⟩,h,u⟩
    · have eq : E x = J x := by unfold E J; rw [m]; ring
      linarith
    exact ⟨.right,n,h,u⟩
  exact ⟨.high,ha,h,u⟩

theorem band_subset (i : Label) : band i ⊆ canonical := by
  rcases i with _|⟨u,k⟩
  · rintro x ⟨ha,hb,hc⟩
    have hc' : 0 < x.2.2 := by linarith
    have he : 0 < E x := by unfold E; positivity
    have hj : 0 < J x := by unfold J; positivity
    have hk : K x < 0 := by
      have hp : 0 < (x.1+x.2.2)^3 := by positivity
      unfold K
      linarith only [hp,sq_nonneg x.2.1]
    exact ⟨ha, mul_pos (sub_pos.mpr hc) hb, he.ne', hj.ne', hk.ne⟩
  rintro x ⟨hr,hb,hc,hK⟩
  exact ⟨axis_lower hr.1, mul_pos_of_neg_of_neg (sub_neg.mpr hc) hb,
    signs hr.2.1, signs hr.2.2, signs hK⟩

theorem separate {i l : Label} (hi : x ∈ band i) (hl : x ∈ band l) : i=l := by
  rcases i with _|⟨i,h⟩ <;> rcases l with _|⟨l,s⟩
  · rfl
  · exact ((not_lt_of_ge hi.2.1.le) hl.2.1).elim
  · exact ((not_lt_of_ge hl.2.1.le) hi.2.1).elim
  rw [same_row hi.1 hl.1, same_sign hi.2.2.2 hl.2.2.2]

theorem classification (x : Point) : x ∈ canonical ↔ ∃! i, x ∈ band i := by
  constructor
  · rintro ⟨ha,hb,he,hj,hk⟩
    have hm : ∃ i, x ∈ band i := by
      rcases mul_pos_iff.mp hb with ⟨hc,hu⟩|⟨hc,hu⟩
      · exact ⟨none,ha,hu,sub_pos.mp hc⟩
      obtain ⟨i,hi⟩ := rows ha he hj
      rcases lt_or_gt_of_ne hk with h|h
      · exact ⟨some (i,false),hi,hu,sub_neg.mp hc,h⟩
      exact ⟨some (i,true),hi,hu,sub_neg.mp hc,h⟩
    obtain ⟨i,hi⟩ := hm
    exact ⟨i,hi,fun _ hl => separate hl hi⟩
  rintro ⟨i,hi,_⟩
  exact band_subset i hi

private theorem axis_open (i : Row) : IsOpen (axis i) := by
  cases i <;> first | exact isOpen_Ioi | exact isOpen_Ioo

private theorem axis_connected (i : Row) : IsConnected (axis i) := by
  cases i <;> first | exact isConnected_Ioi | exact isConnected_Ioo (by norm_num)

section
variable {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}

private theorem sign_open (s : Bool) (hf : Continuous f) :
    IsOpen {x | signed s (f x)} := by
  cases s
  · exact isOpen_lt hf continuous_const
  exact isOpen_lt continuous_const hf

private theorem row_open (i : Row) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    IsOpen {x | row i (f x) (g x) (h x)} :=
  ((axis_open i).preimage hf).inter ((sign_open _ hg).inter (sign_open _ hh))

-- An open tube projected onto a connected base, with interval fibers.
private theorem tube {T : Set (X × ℝ)} {U : Set X}
    (ho : IsOpen T) (hc : IsConnected U)
    (toBase : ∀ p ∈ T, p.1 ∈ U) (lift : ∀ x ∈ U, ∃ t, (x,t) ∈ T)
    (fiber : ∀ x, (ChamberShrinkingEnd.fiber T x).OrdConnected) : IsConnected T := by
  have hs : U ⊆ Prod.fst '' T := by
    intro x hx
    obtain ⟨t,ht⟩ := lift x hx
    exact ⟨(x,t),ht,rfl⟩
  have eq : ChamberShrinkingEnd.above T U = T := by
    exact Subset.antisymm (fun _ h => h.1) (fun x hx => ⟨hx,toBase x hx⟩)
  rw [← eq]
  exact ChamberShrinkingEnd.connected_above ho (fun x => (fiber x).isPreconnected) hc hs
end

theorem open_band (i : Label) : IsOpen (band i) := by
  have hc : Continuous (fun x : Point => 2*x.2.2) := by fun_prop
  rcases i with _|⟨i,h⟩
  · exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd.fst).inter (isOpen_lt continuous_fst hc))
  have he : Continuous E := by unfold E; fun_prop
  have hj : Continuous J := by unfold J; fun_prop
  have hk : Continuous K := by unfold K; fun_prop
  exact (row_open i continuous_fst he hj).inter
    ((isOpen_lt continuous_snd.fst continuous_const).inter
      ((isOpen_lt hc continuous_fst).inter (sign_open h hk)))

private theorem positive_connected : IsConnected (band none) := by
  have hc : Convex ℝ (band none) := by
    intro x hx y hy u v hu hv he
    have cmp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < u*a+v*b := by
      rcases hu.eq_or_lt with h|h
      · subst u
        have hh : v=1 := by linarith
        simpa [hh] using hb
      exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg hv hb.le)
    change 1 < u*x.1+v*y.1 ∧ 0 < u*x.2.1+v*y.2.1 ∧
      u*x.1+v*y.1 < 2*(u*x.2.2+v*y.2.2)
    refine ⟨?_,cmp _ _ hx.2.1 hy.2.1,?_⟩
    · have ht := cmp _ _ (sub_pos.mpr hx.1) (sub_pos.mpr hy.1)
      linarith only [ht,he]
    have ht := cmp _ _ (sub_pos.mpr hx.2.2) (sub_pos.mpr hy.2.2)
    linarith only [ht]
  exact (hc.isPathConnected ⟨(2,1,2),by norm_num [band]⟩).isConnected

-- For negative b use w=b^2 and v=-c/w. This chart crosses c=0
-- without a seam. Positive K always requires v>0.
abbrev Base := ℝ × ℝ
abbrev Raw := Base × ℝ
def allowed : Bool → Set ℝ
  | true => Ioi 0
  | false => univ

def base (i : Row) (k : Bool) : Set Base := {p |
  row i p.1 (1-4*(p.1-1)*p.2) (1-p.1^2*p.2) ∧ p.2 ∈ allowed k}

def cubic (a v w : ℝ) := 4*(v*w-a)^3-27*w
def raw (i : Row) (k : Bool) : Set Raw := {p |
  p.1 ∈ base i k ∧ 0 < p.2 ∧ 2*(-p.1.2*p.2) < p.1.1 ∧ signed k (cubic p.1.1 p.1.2 p.2)}

def lift (x : Raw) : Point := (x.1.1,-Real.sqrt x.2,-x.1.2*x.2)

private theorem base_open (i : Row) (k : Bool) : IsOpen (base i k) := by
  have ht : IsOpen (allowed k) := by cases k <;> first | exact isOpen_univ | exact isOpen_Ioi
  exact (row_open i (f := Prod.fst) (g := fun x : Base => 1-4*(x.1-1)*x.2)
    (h := fun x => 1-x.1^2*x.2) continuous_fst (by fun_prop) (by fun_prop)).inter
      (ht.preimage continuous_snd)

private theorem raw_open (i : Row) (k : Bool) : IsOpen (raw i k) := by
  have hc : Continuous (fun x : Raw => cubic x.1.1 x.1.2 x.2) := by unfold cubic; fun_prop
  have hb : Continuous (fun x : Raw => 2*(-x.1.2*x.2)) := by fun_prop
  exact ((base_open i k).preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt hb continuous_fst.fst).inter (sign_open k hc)))

private theorem sign_mul (h : Bool) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    signed h (x*s) ↔ signed h x := by
  cases h
  · simp only [signed]
    exact ⟨fun hx => neg_of_mul_neg_left hx hs.le, fun hx => mul_neg_of_neg_of_pos hx hs⟩
  simp only [signed]
  exact ⟨fun hx => pos_of_mul_pos_left hx hs.le, fun hx => mul_pos hx hs⟩

private theorem base_exists (i : Row) (k : Bool) (a : ℝ) (h : a ∈ axis i) :
    ∃ v, (a,v) ∈ base i k := by
  have ha := axis_lower h
  have ht : 0 < 4*(a-1) := by linarith
  have hu : 4*(a-1) ≤ a^2 := by nlinarith only [sq_nonneg (a-2)]
  have hv (hn : a ≠ 2) : 4*(a-1) < a^2 := by
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  obtain ⟨s,hs,he,hj⟩ : ∃ s > 0, signed (Esign i) (s-4*(a-1)) ∧ signed (Jsign i) (s-a^2) := by
    have middle (hm : a ≠ 2) : ∃ s > 0, 0 < s-4*(a-1) ∧ s-a^2 < 0 := by
      obtain ⟨s,hs,hs'⟩ := exists_between (hv hm)
      exact ⟨s,ht.trans hs,sub_pos.mpr hs,sub_neg.mpr hs'⟩
    cases i
    · obtain ⟨s,hs,hs'⟩ := exists_between ht
      exact ⟨s,hs,sub_neg.mpr hs',sub_neg.mpr (hs'.trans_le hu)⟩
    · exact middle h.2.ne
    · exact middle (show 2 < a from h).ne'
    obtain ⟨s,hs⟩ := exists_gt (a^2)
    exact ⟨s,(ht.trans_le hu).trans hs,sub_pos.mpr (hu.trans_lt hs),sub_pos.mpr hs⟩
  have hp : 0 < 1/s := by positivity
  have help (t : Bool) (x : ℝ) (hg : signed t (s-x)) : signed t (1-x*(1/s)) := by
    rw [show 1-x*(1/s) = (s-x)*(1/s) by field_simp]
    exact (sign_mul t _ hp).mpr hg
  refine ⟨1/s,⟨h,help _ _ he,help _ _ hj⟩,?_⟩
  cases k
  · exact mem_univ _
  exact hp

private theorem sign_between {h : Bool} {x y z : ℝ}
    (hx : signed h x) (hz : signed h z) (hxy : x ≤ y) (hyz : y ≤ z) : signed h y := by
  cases h
  · exact hyz.trans_lt hz
  exact lt_of_lt_of_le hx hxy

private theorem base_fiber (i : Row) (k : Bool) (a : ℝ) :
    (ChamberShrinkingEnd.fiber (base i k) a).OrdConnected := by
  constructor
  intro x hx y hy z hz
  have ha := axis_lower hx.1.1
  change 1 < a at ha
  have aux {s : Bool} {c : ℝ} (hc : 0 ≤ c)
      (h₁ : signed s (1-c*x)) (h₂ : signed s (1-c*y)) : signed s (1-c*z) :=
    sign_between h₂ h₁ (sub_le_sub_left (mul_le_mul_of_nonneg_left hz.2 hc) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hz.1 hc) _)
  refine ⟨⟨hx.1.1,aux (by positivity) hx.1.2.1 hy.1.2.1,aux (sq_nonneg a) hx.1.2.2 hy.1.2.2⟩,?_⟩
  cases k
  · exact mem_univ _
  exact lt_of_lt_of_le hx.2 hz.1

theorem base_connected (i : Row) (k : Bool) : IsConnected (base i k) :=
  tube (base_open i k) (axis_connected i) (fun _ h => h.1.1) (base_exists i k) (base_fiber i k)

private theorem negative {a v w : ℝ} (hw : 0 < w) (hu : v*w ≤ a) : cubic a v w < 0 := by
  have hb := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (v*w-a)) (sub_nonpos.mpr hu)
  unfold cubic
  nlinarith only [hw,hb]

private theorem beyond {a v w : ℝ} (ha : 0 < a) (hw : 0 < w) (hc : 0 ≤ cubic a v w) :
    0 < v ∧ 0 < v*w-a := by
  have hu : a < v*w := lt_of_not_ge fun h => (negative hw h).not_ge hc
  exact ⟨pos_of_mul_pos_left (ha.trans hu) hw.le,sub_pos.mpr hu⟩

-- Once nonnegative, the cubic divided by w strictly increases.
private theorem rise {a v x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hxy : x < y)
    (hc : 0 ≤ cubic a v x) : 0 < cubic a v y := by
  obtain ⟨hv,h₀⟩ := beyond ha hx hc
  let u := v*x-a
  let w := v*y-a
  have hu : 0 < u := h₀
  have huw : u < w := sub_lt_sub_right (mul_lt_mul_of_pos_left hxy hv) _
  have hw := hu.trans huw
  have h : u*y < w*x := by
    unfold u w
    nlinarith only [mul_lt_mul_of_pos_left hxy ha]
  have cmp : u^3*y < w^3*x := by
    calc
      _ = u^2*(u*y) := by ring
      _ < u^2*(w*x) := mul_lt_mul_of_pos_left h (sq_pos_of_pos hu)
      _ ≤ w^2*(w*x) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le huw.le 2) (by positivity)
      _ = _ := by ring
  change 0 ≤ 4*u^3-27*x at hc
  change 0 < 4*w^3-27*y
  apply pos_of_mul_pos_left (b := x) _ hx.le
  nlinarith only [cmp,mul_nonneg hc (hx.trans hxy).le]

private theorem raw_fiber (i : Row) (k : Bool) (p : Base) :
    (ChamberShrinkingEnd.fiber (raw i k) p).OrdConnected := by
  constructor
  intro x hx y hy z hz
  change (p,x) ∈ raw i k at hx
  change (p,y) ∈ raw i k at hy
  have ha : 0 < p.1 := zero_lt_one.trans (axis_lower hx.1.1.1)
  have ht : 0 < z := hx.2.1.trans_le hz.1
  have hm : 2*(-p.2*z) < p.1 := by
    rcases le_total 0 p.2 with hv|hv
    · nlinarith only [mul_nonneg hv ht.le,ha]
    have hg : 2*(-p.2*y) < p.1 := hy.2.2.1
    linarith only [hg,mul_le_mul_of_nonneg_left hz.2 (neg_nonneg.mpr hv)]
  refine ⟨hx.1,ht,hm,?_⟩
  cases k
  · have hh : cubic p.1 p.2 y < 0 := hy.2.2.2
    change cubic p.1 p.2 z < 0
    rcases hz.2.eq_or_lt with e|h
    · rwa [e]
    exact lt_of_not_ge fun hu => hh.not_ge (rise ha ht h hu).le
  have hh : 0 < cubic p.1 p.2 x := hx.2.2.2
  change 0 < cubic p.1 p.2 z
  rcases hz.1.eq_or_lt with e|h
  · rwa [← e]
  exact rise ha hx.2.1 h hh.le

private theorem raw_exists (i : Row) (k : Bool) (p : Base) (hp : p ∈ base i k) :
    ∃ w, (p,w) ∈ raw i k := by
  rcases p with ⟨a,v⟩
  have ha : 1 < a := axis_lower hp.1.1
  cases k
  · let w := a/(4*(1+|v|))
    have hw : 0 < w := by unfold w; positivity
    have hu : w*(4*(1+|v|)) = a := by unfold w; field_simp
    have hl := mul_le_mul_of_nonneg_right (neg_le_abs v) hw.le
    have hr := mul_le_mul_of_nonneg_right (le_abs_self v) hw.le
    have ht : 2*(-v*w) < a := by linarith only [ha,hw,hu,hl]
    have hb : v*w ≤ a := by linarith only [ha,hw,hu,hr]
    exact ⟨w,hp,hw,ht,negative hw hb⟩
  have hv : 0 < v := hp.2
  obtain ⟨z,hz⟩ := exists_gt (max a (27/v))
  have ha' := lt_of_le_of_lt (le_max_left _ _) hz
  have hz1 : 1 < z := ha.trans ha'
  have hz' : 27/v < z := lt_of_le_of_lt (le_max_right _ _) hz
  let w := (a+z)/v
  have hw : 0 < w := by unfold w; positivity
  have he : v*w-a = z := by unfold w; field_simp; ring
  have hh : 27*w < 2*z^2 := by
    calc
      _ = (27/v)*(a+z) := by unfold w; ring
      _ < z*(a+z) := mul_lt_mul_of_pos_right hz' (by positivity)
      _ < _ := by nlinarith only [mul_lt_mul_of_pos_left ha' (zero_lt_one.trans hz1)]
  have hi : 0 < cubic a v w := by
    rw [cubic,he]
    nlinarith only [hh,mul_pos (sq_pos_of_pos (zero_lt_one.trans hz1)) (sub_pos.mpr hz1)]
  exact ⟨w,hp,hw,show 2*(-v*w) < a by nlinarith only [ha,mul_pos hv hw],hi⟩

theorem raw_connected (i : Row) (k : Bool) : IsConnected (raw i k) :=
  tube (raw_open i k) (base_connected i k) (fun _ h => h.1) (raw_exists i k) (raw_fiber i k)

private theorem lift_iff (i : Row) (k : Bool) {a v w : ℝ} (hw : 0 < w) :
    lift ((a,v),w) ∈ band (some (i,k)) ↔ ((a,v),w) ∈ raw i k := by
  have hE : E (lift ((a,v),w)) = (1-4*(a-1)*v)*w := by
    change (-Real.sqrt w)^2+4*(a-1)*(-v*w)=_
    rw [neg_sq, Real.sq_sqrt hw.le]
    ring
  have hJ : J (lift ((a,v),w)) = (1-a^2*v)*w := by
    change (-Real.sqrt w)^2+a^2*(-v*w)=_
    rw [neg_sq, Real.sq_sqrt hw.le]
    ring
  have hK : K (lift ((a,v),w)) = cubic a v w := by
    change -4*(a+(-v*w))^3-27*(-Real.sqrt w)^2 = 4*(v*w-a)^3-27*w
    rw [neg_sq, Real.sq_sqrt hw.le]
    ring
  have hr : row i a (E (lift ((a,v),w))) (J (lift ((a,v),w))) ↔
      row i a (1-4*(a-1)*v) (1-a^2*v) := by
    rw [hE,hJ]
    unfold row
    rw [sign_mul _ _ hw, sign_mul _ _ hw]
  change (row i a (E (lift ((a,v),w))) (J (lift ((a,v),w))) ∧
    -Real.sqrt w < 0 ∧ 2*(-v*w) < a ∧ signed k (K (lift ((a,v),w)))) ↔ _
  rw [hr,hK]
  constructor
  · rintro ⟨h,_,hu,hk⟩
    refine ⟨⟨h,?_⟩,hw,hu,hk⟩
    cases k
    · exact mem_univ _
    exact (beyond (zero_lt_one.trans (axis_lower h.1)) hw
      (show 0 < cubic a v w from hk).le).1
  rintro ⟨⟨h,_⟩,_,hu,hk⟩
  exact ⟨h,neg_neg_of_pos (Real.sqrt_pos.mpr hw),hu,hk⟩

theorem image_band (i : Row) (k : Bool) : lift '' raw i k = band (some (i,k)) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨a,v⟩,w⟩,h,rfl⟩
    exact (lift_iff i k h.2.1).mpr h
  rintro ⟨a,b,c⟩ hx
  have hb : b < 0 := hx.2.1
  have hw : 0 < b^2 := sq_pos_of_neg hb
  have ht : lift ((a,-c/b^2),b^2)=(a,b,c) := by
    have hc : -(-c/b^2)*b^2=c := by field_simp [ne_of_lt hb]
    change (a,-Real.sqrt (b^2),-(-c/b^2)*b^2)=(a,b,c)
    rw [hc,Real.sqrt_sq_eq_abs,abs_of_neg hb,neg_neg]
  exact ⟨((a,-c/b^2),b^2),(lift_iff i k hw).mp (ht.symm ▸ hx),ht⟩

theorem pathConnected_band (i : Label) : IsPathConnected (band i) := by
  apply (open_band i).isConnected_iff_isPathConnected.mp
  rcases i with _|⟨i,k⟩
  · exact positive_connected
  rw [← image_band]
  have hf : Continuous lift := by unfold lift; fun_prop
  exact (raw_connected i k).image lift hf.continuousOn

/-- The full connected and path components, in the original coordinates. -/
theorem components {z : Point} {i : Label} (hz : z ∈ band i) :
    connectedComponentIn canonical z = band i ∧ pathComponentIn canonical z = band i := by
  let V := ⋃ (j : Label) (_ : j ≠ i), band j
  have ho : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => open_band j
  have hd : Disjoint (band i) V := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hy
    exact hj (separate hj' hx)
  have hs : canonical ⊆ band i ∪ V := by
    intro x hx
    obtain ⟨j,hj,_⟩ := (classification x).mp hx
    by_cases h : j=i
    · exact .inl (h ▸ hj)
    exact .inr (mem_iUnion₂.mpr ⟨j,h,hj⟩)
  have hsub := band_subset i
  have hc (S : Set Point) (hzc : z ∈ S) (hu : S ⊆ canonical) (hp : IsPreconnected S) :
      S ⊆ band i :=
    hp.subset_left_of_subset_union (open_band i) ho hd (hu.trans hs) ⟨z,hzc,hz⟩
  have hp := pathConnected_band i
  have h₁ := hp.isConnected.2.subset_connectedComponentIn hz hsub
  have h₂ := hp.subset_pathComponentIn hz hsub
  exact ⟨Subset.antisymm (hc _ (h₁ hz) (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn) h₁,
    Subset.antisymm (hc _ (h₂ hz) pathComponentIn_subset (isPathConnected_pathComponentIn (hsub hz)).isConnected.2) h₂⟩

theorem component_counts :
    (connectedComponentIn canonical '' canonical).ncard = 9 ∧
      (pathComponentIn canonical '' canonical).ncard = 9 := by
  have hi : Function.Injective band := by
    intro i j h
    obtain ⟨z,hz⟩ := (pathConnected_band i).isConnected.1
    exact separate hz (h ▸ hz)
  have calc_count (c : Point → Set Point) (h : ∀ z i, z ∈ band i → c z=band i) :
      (c '' canonical).ncard=9 := by
    have he : c '' canonical=range band := by
      apply Subset.antisymm
      · rintro _ ⟨z,hz,rfl⟩
        obtain ⟨i,hi',_⟩ := (classification z).mp hz
        exact ⟨i,(h z i hi').symm⟩
      rintro _ ⟨i,rfl⟩
      obtain ⟨z,hz⟩ := (pathConnected_band i).isConnected.1
      exact ⟨z,band_subset i hz,h z i hz⟩
    rw [he,ncard_range_of_injective hi,Nat.card_eq_fintype_card,count]
  exact ⟨calc_count _ fun _ _ h => (components h).1,calc_count _ fun _ _ h => (components h).2⟩

/-- In the region J > 0, K < 0 with b < 0, the entire segment
from c to 0 with the same a and b stays in the same path component. -/
theorem through_zero {a b c d : ℝ} (ha : 1 < a) (hb : b < 0) (hc : 2*c < a)
    (hj : 0 < J (a,b,c)) (hk : K (a,b,c) < 0) (hd : d ∈ uIcc c 0) :
    (a,b,d) ∈ pathComponentIn canonical (a,b,c) := by
  have high {u : ℝ} (h : u ∈ uIcc c 0) : (a,b,u) ∈ band (some (.high,false)) := by
    have hb2 : 0 < b^2 := sq_pos_of_neg hb
    rcases le_total c 0 with h₁|h₁
    · rw [uIcc_of_le h₁] at h
      have hm : 2*u < a := by linarith only [ha,h.2]
      have hj' : 0 < J (a,b,u) := by
        apply hj.trans_le
        change b^2+a^2*c ≤ b^2+a^2*u
        gcongr
        exact h.1
      have he' : 0 < E (a,b,u) := by
        apply hj'.trans_le
        change b^2+a^2*u ≤ b^2+4*(a-1)*u
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a-2)) h.2]
      have hk' : K (a,b,u) < 0 := by
        apply lt_of_le_of_lt _ hk
        change -4*(a+u)^3-27*b^2 ≤ -4*(a+c)^3-27*b^2
        have hg : (a+c)^3 ≤ (a+u)^3 := (show Odd 3 by decide).strictMono_pow.monotone
          (add_le_add_right h.1 a)
        linarith only [hg]
      exact ⟨⟨ha,he',hj'⟩,hb,hm,hk'⟩
    rw [uIcc_of_ge h₁] at h
    have hu := h.1
    have hm : 2*u < a := by linarith only [hc,h.2]
    have he' : 0 < E (a,b,u) := by change 0 < b^2+4*(a-1)*u; positivity
    have hj' : 0 < J (a,b,u) := by change 0 < b^2+a^2*u; positivity
    have hk' : K (a,b,u) < 0 := by
      change -4*(a+u)^3-27*b^2 < 0
      have hp : 0 < (a+u)^3 := by positivity
      linarith only [hp,hb2]
    exact ⟨⟨ha,he',hj'⟩,hb,hm,hk'⟩
  rw [(components (high left_mem_uIcc)).2]
  exact high hd

/-- Both signs of K split at a = 2 in the middle range E > 0, J < 0. -/
theorem middle_split {x y : Point} {k l : Bool}
    (hx : x ∈ band (some (.left,k))) (hy : y ∈ band (some (.right,l))) :
    y ∉ connectedComponentIn canonical x := by
  rw [(components hx).1]
  intro hv
  have hh := separate hv hy
  cases hh

end ChamberDoublePlane

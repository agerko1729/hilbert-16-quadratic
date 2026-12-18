/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberAffinePair.lean from the manuscript archive.
   Only imports have been renamed. -/
/- The paired P comparison for the opposite affine collision.
Use the common tangent slope as parameter to avoid an inverse
height function and its endpoint regularity. -/
import StrandRefAffineSmall261

noncomputable section
open Set ChamberAffineSmall
namespace ChamberAffinePair

private def D (r : ℝ) := 3*r/(1-2*r)
def G (r z : ℝ) := z*(1-z)/(z+r)
private def E (r z : ℝ) := r+(1-r)*z
private def C (r z : ℝ) := (z+r)*(1-z)
private def t (r z : ℝ) := -r*z/E r z
def S (r z : ℝ) := 2*D r + 2*(1+D r)*z^2/C r z
private def S' (r z : ℝ) := 2*(1+D r)*z*(E r z+r)/(C r z)^2

variable {r x y z a b : ℝ}

private theorem Epos (hr : 0 < r) (hr' : r < 1/5) (hz : -r < z) :
    0 < E r z := by
  unfold E
  nlinarith [mul_pos (show 0 < 1-r by linarith) (show 0 < z+r by linarith)]

private theorem Cpos (hz : -r < z) (hz' : z < 1) : 0 < C r z :=
  mul_pos (by linarith) (by linarith)

private theorem Dpos (hr : 0 < r) (hr' : r < 1/5) : 0 < D r :=
  div_pos (by linarith) (by linarith)

private theorem tshift (he : 0 < E r z) : t r z + r = r^2*(1-z)/E r z := by
  unfold t
  field_simp
  unfold E
  ring

private theorem tsub (he : 0 < E r z) : 1 - t r z = (z+r)/E r z := by
  unfold t
  field_simp
  unfold E
  ring

private theorem tzone (hr : 0 < r) (hr' : r < 1/5) (hz : -r < z) (hz' : z < 1) :
    -r < t r z ∧ t r z < 1 := by
  have he := Epos hr hr' hz
  constructor
  · have hp : 0 < t r z + r := by
      rw [tshift he]
      exact div_pos (mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hz')) he
    linarith
  · apply sub_pos.mp
    rw [tsub he]
    exact div_pos (by linarith) he

private theorem ttwice (hr : 0 < r) (he : 0 < E r z) : t r (t r z) = z := by
  have ht : E r (t r z) = r^2/E r z := by
    change r+(1-r)*(-r*z/E r z) = r^2/E r z
    field_simp
    unfold E
    ring
  change -r*t r z/E r (t r z) = z
  rw [ht]
  unfold t
  field_simp

private theorem tslope (hr : 0 < r) (hr' : r < 1/5) (hz : -r < z) (hz' : z < 1) :
    S r (t r z) = S r z := by
  have he := Epos hr hr' hz
  unfold S C
  rw [tshift he, tsub he]
  unfold t
  have h1 : 0 < 1-z := by linarith
  have h2 : 0 < z+r := by linarith
  field_simp

private theorem dE : HasDerivAt (E r) (1-r) z := by
  apply (((hasDerivAt_id' z).const_mul (1-r)).const_add r).congr_deriv
  ring

private theorem dt (he : 0 < E r z) : HasDerivAt (t r) (-r^2/(E r z)^2) z := by
  apply (((hasDerivAt_id' z).const_mul (-r)).fun_div dE he.ne').congr_deriv
  field_simp
  unfold E
  ring

private theorem dS (hz : -r < z) (hz' : z < 1) : HasDerivAt (S r) (S' r z) z := by
  have I := hasDerivAt_id' z
  have dc := (I.add_const r).fun_mul (I.const_sub 1)
  have dn := (I.fun_pow 2).const_mul (2*(1+D r))
  apply ((dn.fun_div dc (Cpos hz hz').ne').const_add (2*D r)).congr_deriv
  dsimp [S', C, E]
  ring

theorem dP (hr : 0 < r) (hr' : r < 1/5) (hz : -r < z) (hz' : z < 1) :
    HasDerivAt (P r) (S r z * G r z) z := by
  have I := hasDerivAt_id' z
  have ha : 0 < z+r := by linarith
  have hb : 0 < 1-z := by linarith
  have hc : 0 < 1-2*r := by linarith
  apply (((I.fun_pow 2).fun_mul (I.const_add (D r))).fun_div (I.add_const r) ha.ne').congr_deriv
  dsimp [S, G, C, D]
  field_simp
  ring

private def J (r z : ℝ) := (1-z)^2*(E r z)^3/(r*(z+r)^2)
private def jcoef (r z : ℝ) := (1-z)*(E r z)^2/(r*(z+r)^3)
private def A (r z : ℝ) := (1-5*r)*E r z - 3*(1-r)*z^2
private def L (r z : ℝ) := H r z - H r (t r z)
private def lcoef (r z : ℝ) := r*z*(z+r)/((1-z)*(E r z)^3)

private theorem dJ (hr : 0 < r) (hz : -r < z) :
    HasDerivAt (J r) (jcoef r z * A r z) z := by
  have I := hasDerivAt_id' z
  have h2 : 0 < z+r := by linarith
  have h3 : r*(z+r)^2 ≠ 0 := by positivity
  have dn := ((I.const_sub 1).fun_pow 2).fun_mul ((dE (r := r)).fun_pow 3)
  have dd := ((I.add_const r).fun_pow 2).const_mul r
  apply (dn.fun_div dd h3).congr_deriv
  dsimp [jcoef, A]
  field_simp
  unfold E
  ring

private theorem dL (hr : 0 < r) (hr' : r < 1/5) (hz : -r < z) (hz' : z < 1) :
    HasDerivAt (L r) (lcoef r z * (J r z-1)) z := by
  have he := Epos hr hr' hz
  have ht := tzone hr hr' hz hz'
  have h1 : 0 < 1-z := by linarith
  have h2 : 0 < z+r := by linarith
  apply ((height_deriv hr hz).fun_sub ((height_deriv hr ht.1).comp z (dt he))).congr_deriv
  rw [tshift he, tsub he]
  unfold t lcoef J
  field_simp

private theorem jpos (hr : 0 < r) (hr' : r < 1/5) (hz : 0 < z) (hz' : z < 1) :
    0 < jcoef r z := by
  unfold jcoef
  have he := Epos hr hr' (show -r < z by linarith)
  positivity

private theorem lpos (hr : 0 < r) (hr' : r < 1/5) (hz : 0 < z) (hz' : z < 1) :
    0 < lcoef r z := by
  unfold lcoef
  have he := Epos hr hr' (show -r < z by linarith)
  positivity

-- A(z)/z decreases strictly for positive z.
private theorem a_drop (hr : 0 < r) (hr' : r < 1/5)
    (ha : 0 < a) (hab : a < b) (h : A r a ≤ 0) : A r b < 0 := by
  have hid : A r a*b - A r b*a = (b-a)*((1-5*r)*r + 3*(1-r)*a*b) := by
    unfold A E
    ring
  have h1 : 0 < 1-5*r := by linarith
  have h2 : 0 < 1-r := by linarith
  have hb : 0 < b := ha.trans hab
  have hs : 0 < A r a*b - A r b*a := by rw [hid]; positivity
  by_contra! hh
  linarith only [hs, mul_nonneg hh ha.le, mul_nonpos_of_nonpos_of_nonneg h hb.le]

-- Two mean value steps propagate a single downcrossing from the
-- derivative of f to the deviation of f from its initial value.
private theorem drop {f k w : ℝ → ℝ}
    (hd : ∀ z ∈ Ico 0 1, HasDerivAt f (k z * w z) z)
    (hk : ∀ z ∈ Ioo 0 1, 0 < k z)
    (hw : ∀ u v, 0 < u → u < v → v < 1 → w u ≤ 0 → w v < 0)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (h : f a ≤ f 0) : f b < f a := by
  have slope : ∀ {c d : ℝ}, 0 ≤ c → c < d → d < 1 →
      ∃ z ∈ Ioo c d, k z * w z = (f d - f c)/(d-c) := by
    intro c d hc hcd hd1
    obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f hcd
      (fun u hu => (hd u ⟨hc.trans hu.1, hu.2.trans_lt hd1⟩).continuousAt.continuousWithinAt)
      (fun u hu => (hd u ⟨hc.trans hu.1.le, hu.2.trans hd1⟩).differentiableAt.differentiableWithinAt)
    exact ⟨z, hz, (hd z ⟨hc.trans hz.1.le, hz.2.trans hd1⟩).deriv.symm.trans e⟩
  obtain ⟨u, hu, eu⟩ := slope le_rfl ha (hab.trans hb)
  obtain ⟨v, hv, ev⟩ := slope ha.le hab hb
  have ku := hk u ⟨hu.1, hu.2.trans (hab.trans hb)⟩
  have kv := hk v ⟨ha.trans hv.1, hv.2.trans hb⟩
  have wu : w u ≤ 0 := by
    by_contra! hu'
    have hp := mul_pos ku hu'
    rw [eu] at hp
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr ha.le))) hp
  have wv := hw u v hu.1 (hu.2.trans hv.1) (hv.2.trans hb) wu
  have hn := mul_neg_of_pos_of_neg kv wv
  rw [ev, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hn
  exact sub_neg.mp hn

private theorem j_drop (hr : 0 < r) (hr' : r < 1/5)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (h : J r a - 1 ≤ 0) :
    J r b - 1 < 0 := by
  have j0 : J r 0 = 1 := by
    unfold J E
    simp
    field_simp
  have h' : J r a ≤ J r 0 := by rw [j0]; linarith
  have hv := drop (f := J r) (k := jcoef r) (w := A r)
    (fun z hz => dJ hr (by linarith [hz.1]))
    (fun z hz => jpos hr hr' hz.1 hz.2)
    (fun u v hu huv _ h => a_drop hr hr' hu huv h) ha hab hb h'
  linarith

private theorem l_drop (hr : 0 < r) (hr' : r < 1/5)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (h : L r a ≤ 0) :
    L r b < 0 := by
  have h' : L r a ≤ L r 0 := by simpa only [show L r 0 = 0 by simp [L,t]] using h
  have hv := drop (f := L r) (k := lcoef r) (w := fun z => J r z-1)
    (fun z hz => dL hr hr' (by linarith [hz.1]) hz.2)
    (fun z hz => lpos hr hr' hz.1 hz.2)
    (fun u v hu huv hv h => j_drop hr hr' hu huv hv h) ha hab hb h'
  exact hv.trans_le h

private theorem S'pos (hr : 0 < r) (hr' : r < 1/5) (hz : 0 < z) (hz' : z < 1) :
    0 < S' r z := by
  have ha : -r < z := by linarith
  have he := Epos hr hr' ha
  have hd := Dpos hr hr'
  have hc := Cpos ha hz'
  unfold S'
  positivity

private theorem S'neg (hr : 0 < r) (hr' : r < 1/5) (hz : -r < z) (hz' : z < 0) :
    S' r z < 0 := by
  have he := Epos hr hr' hz
  have hd := Dpos hr hr'
  have hc := Cpos hz (show z < 1 by linarith)
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hz') (by positivity))
    (sq_pos_of_pos hc)

-- B is the difference of the two vertical intercepts at equal tangent slope.
private def B (r x : ℝ) := P r (t r x) - P r x + S r x * L r x

private theorem dB (hr : 0 < r) (hr' : r < 1/5) (hz : -r < z) (hz' : z < 1) :
    HasDerivAt (B r) (S' r z * L r z) z := by
  have ht := tzone hr hr' hz hz'
  have dv := dt (Epos hr hr' hz)
  have p := ((dP hr hr' ht.1 ht.2).comp z dv).fun_sub (dP hr hr' hz hz')
  have l := (height_deriv hr hz).fun_sub ((height_deriv hr ht.1).comp z dv)
  apply (p.fun_add ((dS hz hz').fun_mul l)).congr_deriv
  rw [tslope hr hr' hz hz']
  dsimp [L,G]
  ring

private theorem b_before (hr : 0 < r) (hr' : r < 1/5)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (h : 0 < B r b) :
    0 < B r a := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · exact h
  by_contra! ha'
  have h' : B r a ≤ B r 0 := by simpa only [show B r 0 = 0 by simp [B,L,t]] using ha'
  have hv := drop (f := B r) (k := S' r) (w := L r)
    (fun z hz => dB hr hr' (by linarith [hz.1]) hz.2)
    (fun z hz => S'pos hr hr' hz.1 hz.2)
    (fun u v hu huv hv h => l_drop hr hr' hu huv hv h) ha hab hb h'
  linarith

private theorem Gpos (hr : 0 < r) (hz : 0 < z) (hz' : z < 1) :
    0 < G r z := by unfold G; positivity

private theorem Gneg (hz : -r < z) (hz' : z < 0) :
    G r z < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hz' (by linarith)) (by linarith)

theorem height_dec (hr : 0 < r) : StrictAntiOn (H r) (Ioc (-r) 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun z hz => (height_deriv hr hz.1).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  intro z hz
  rw [(height_deriv hr hz.1).deriv]
  exact Gneg hz.1 hz.2

theorem Sneg (hr : 0 < r) (hr' : r < 1/5) :
    StrictAntiOn (S r) (Ioc (-r) 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun z hz => (dS hz.1 (by linarith [hz.2])).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  intro z hz
  rw [(dS hz.1 (by linarith [hz.2])).deriv]
  exact S'neg hr hr' hz.1 hz.2

theorem S_positive (hr : 0 < r) (hr' : r < 1/5) (hz : -r < z) (hz' : z < 1) :
    0 < S r z := by
  have hd := Dpos hr hr'
  have hc := Cpos hz hz'
  unfold S
  positivity

private theorem Spos (hr : 0 < r) (hr' : r < 1/5) :
    StrictMonoOn (S r) (Ico 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun z hz => (dS (r := r) (by linarith [hz.1]) hz.2).continuousAt.continuousWithinAt)
  rw [interior_Ico]
  intro z hz
  rw [(dS (r := r) (by linarith [hz.1]) hz.2).deriv]
  exact S'pos hr hr' hz.1 hz.2

def intercept (r s z : ℝ) := P r z - s * H r z

private theorem ci (hr : 0 < r) (hz : -r < z) (s : ℝ) :
    ContinuousAt (intercept r s) z := by
  have hp : ContinuousAt (P r) z := by
    unfold P
    exact ((continuousAt_id.pow 2).mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_id.add continuousAt_const) (by dsimp; linarith)
  exact hp.sub (continuousAt_const.mul (height_deriv hr hz).continuousAt)

private theorem di (hr : 0 < r) (hr' : r < 1/5) (hz : -r < z) (hz' : z < 1) (s : ℝ) :
    HasDerivAt (intercept r s) ((S r z-s)*G r z) z := by
  apply ((dP hr hr' hz hz').fun_sub ((height_deriv hr hz).const_mul s)).congr_deriv
  unfold G
  ring

-- A support line to the negative branch lies below its whole graph.
theorem support (hr : 0 < r) (hr' : r < 1/5)
    (ha : -r < a) (ha' : a < 0) (hb : -r < b) (hb' : b < 0) :
    intercept r (S r a) a ≤ intercept r (S r a) b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hinc : StrictMonoOn (intercept r (S r a)) (Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun z hz => (ci hr (ha.trans_le hz.1) _).continuousWithinAt)
      rw [interior_Icc]
      intro z hz
      have h0 := ha.trans hz.1
      have h1 := hz.2.trans hb'
      rw [(di hr hr' h0 (by linarith) _).deriv]
      have h := Sneg hr hr' ⟨ha,ha'.le⟩ ⟨h0,h1.le⟩ hz.1
      exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (Gneg h0 h1)
    exact (hinc ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab).le
  · exact le_rfl
  · have hdec : StrictAntiOn (intercept r (S r a)) (Icc b a) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun z hz => (ci hr (hb.trans_le hz.1) _).continuousWithinAt)
      rw [interior_Icc]
      intro z hz
      have h0 := hb.trans hz.1
      have h1 := hz.2.trans ha'
      rw [(di hr hr' h0 (by linarith) _).deriv]
      have h := Sneg hr hr' ⟨h0,h1.le⟩ ⟨ha,ha'.le⟩ hz.2
      exact mul_neg_of_pos_of_neg (sub_pos.mpr h) (Gneg h0 h1)
    exact (hdec ⟨le_rfl,hba.le⟩ ⟨hba.le,le_rfl⟩ hba).le

private theorem support_right (hr : 0 < r) (hr' : r < 1/5) (ha : 0 < a) (ha' : a < 1) :
    StrictMonoOn (intercept r (S r a)) (Icc a 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z hz => (ci hr (by linarith [hz.1]) _).continuousWithinAt)
  rw [interior_Icc]
  intro z hz
  have h0 := ha.trans hz.1
  rw [(di hr hr' (by linarith) hz.2 _).deriv]
  have h := Spos hr hr' ⟨ha.le,ha'⟩ ⟨h0.le,hz.2⟩ hz.1
  exact mul_pos (sub_pos.mpr h) (Gpos hr h0 hz.2)

private theorem B_eq (r x : ℝ) :
    B r x = intercept r (S r x) (t r x) - intercept r (S r x) x := by
  unfold B intercept L
  ring

/-- For the whole parameter range, the strict comparison at the
saddle height implies the strict comparison at every lower positive
height. No inverse or derivative of the paired height is assumed. -/
theorem paired (hr : 0 < r) (hr' : r < 1/5)
    (ha : -r < a) (ha' : a < 0) (eq1 : H r 1 = H r a) (ep : P r 1 < P r a)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : -r < y) (hy' : y < 0)
    (eq : H r x = H r y) : P r x < P r y := by
  let m := t r a
  have hm : 0 < m := div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hr) ha')
    (Epos hr hr' ha)
  have hm' : m < 1 := (tzone hr hr' ha (by linarith)).2
  have htm : t r m = a := ttwice hr (Epos hr hr' ha)
  have hsm : S r m = S r a := tslope hr hr' ha (by linarith)
  have endlt : intercept r (S r m) 1 < intercept r (S r m) a := by
    unfold intercept
    rw [eq1]
    exact sub_lt_sub_right ep _
  have inc := support_right hr hr' hm hm'
  have hmB : 0 < B r m := by
    rw [B_eq, htm, sub_pos]
    exact (inc ⟨le_rfl,hm'.le⟩ ⟨hm'.le,le_rfl⟩ hm').trans endlt
  rcases le_total x m with hxm | hmx
  · have hxx : -r < x := by linarith
    have hx1 := hxm.trans_lt hm'
    have bx := b_before hr hr' hx hxm hm' hmB
    rw [B_eq, sub_pos] at bx
    have ht := (tzone hr hr' hxx hx1).1
    have ht' : t r x < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hx) (Epos hr hr' hxx)
    have hs := support hr hr' ht ht' hy hy'
    rw [tslope hr hr' hxx hx1] at hs
    have h := bx.trans_le hs
    unfold intercept at h
    rw [eq] at h
    exact (sub_lt_sub_iff_right _).1 h
  · have hs := support hr hr' ha ha' hy hy'
    rw [← hsm] at hs
    have hlt := inc.monotoneOn ⟨hmx,hx'⟩ ⟨hm'.le,le_rfl⟩ hx'
    have h := hlt.trans_lt (endlt.trans_le hs)
    unfold intercept at h
    rw [eq] at h
    exact (sub_lt_sub_iff_right _).1 h

/-- Every positive height is attained on the negative branch. -/
theorem partner (hr : 0 < r) (hx : 0 < x) :
    ∃ y, -r < y ∧ y < 0 ∧ H r y = x := by
  let v := (x + r*(1+r) + r^2)/(r*(1+r))
  have hv : 0 < v := by dsimp [v]; positivity
  let a := r*(Real.exp (-v) - 1)
  have ha : -r < a := by
    unfold a
    nlinarith only [mul_pos hr (Real.exp_pos (-v))]
  have ha' : a < 0 := mul_neg_of_pos_of_neg hr
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv)))
  have he : 1+a/r = Real.exp (-v) := by unfold a; field_simp; ring
  have hv' : r*(1+r)*v = x+r*(1+r)+r^2 := by unfold v; field_simp
  have hax : x ≤ H r a := by
    unfold H
    rw [he, Real.log_exp]
    nlinarith only [hv', mul_pos (show 0 < 1+r by linarith) (show 0 < a+r by linarith),
      mul_pos (show 0 < r-a by linarith) (show 0 < r+a by linarith), sq_nonneg r]
  have h0 : H r 0 = 0 := by simp [H]
  have hc : ContinuousOn (H r) (Icc a 0) :=
    fun z hz => (height_deriv hr (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨y,hy,e⟩ := intermediate_value_Icc' ha'.le hc
    (show x ∈ Icc (H r 0) (H r a) from ⟨by rw [h0]; exact hx.le, hax⟩)
  have hy' : y < 0 := by
    rcases eq_or_lt_of_le hy.2 with h | h
    · rw [h,h0] at e
      linarith
    · exact h
  exact ⟨y, ha.trans_le hy.1, hy', e⟩

/-- The explicit small parameter range needs no endpoint premise. -/
theorem paired_small (hr : 0 < r) (hr' : r ≤ 1/100)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : -r < y) (hy' : y < 0)
    (eq : H r x = H r y) : P r x < P r y := by
  obtain ⟨a,ha,ha',e⟩ := partner hr (height_pos hr)
  have hs : r*(a/r) = a := by field_simp
  have hl : -1 < a/r := (lt_div_iff₀ hr).2 (by linarith)
  have h := saddle hr hr' hl (div_neg_of_neg_of_pos ha' hr) (by rw [hs,e])
  rw [hs] at h
  exact paired hr (by linarith) ha ha' e.symm (h.2.trans h.1) hx hx' hy hy' eq

end ChamberAffinePair

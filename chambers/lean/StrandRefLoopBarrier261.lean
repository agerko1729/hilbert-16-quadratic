/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberLoopBarrier.lean from the manuscript archive.
   Only imports have been renamed. -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter MeasureTheory
namespace ChamberLoopBarrier

/- The pressure comparison in the two large A barrier arguments.
   D is the tilted smooth moment, K the pole kernel, F the combined
   test after centering. The proof only uses the signs of the weight
   difference and the first-moment identity. -/

def r (q y : ℝ) : ℝ := y^(-(2*q))/y
def B (q a y : ℝ) : ℝ := y^(1-2*q)/(y-a)
def K (q a y : ℝ) := y*(2*q*y+(1-2*q)*a)/(y-a)^2
def delta (q y : ℝ) := (1+2*q)/(1+y)-1/(1+y)^2
def D (q h y : ℝ) := delta q y-h*y
def center (q h l : ℝ) := min (2*q) (D q h l)
def F (q A h d t y : ℝ) := D q h y-d+t*K q A y
def tilt (q A n : ℝ) := (delta q n-2*q+K q A n)/n
def fraction (q A l n : ℝ) :=
  (center q (tilt q A n) l-D q (tilt q A n) n)/K q A n

variable {q A x y a b h l L n d t : ℝ}

private theorem K_delta (hy : 0 < y) : K q (-1) y = 2*q-delta q y := by
  unfold K delta
  rw [show y- -1=1+y by ring]
  field_simp
  ring

theorem rpos (hy : 0 < y) : 0 < r q y := by unfold r; positivity

theorem kpos (hq : 0 < q) (hu : q < 1/2) (ha : 0 < A) (hy : 0 < y) :
    0 ≤ K q A y := by
  unfold K
  have hh : 0 < 1-2*q := by linarith
  positivity

private theorem kfrac (ha : A < y) :
    K q A y = 2*q+(1+2*q)*(A/(y-A))+(A/(y-A))^2 := by
  unfold K
  field_simp [(sub_pos.mpr ha).ne']
  ring

theorem khigh (hq : 0 < q) (ha : 0 < A) (hy : A < y) : 2*q < K q A y := by
  rw [kfrac hy]
  have ht : 0 < (1+2*q)*(A/(y-A)) := by positivity
  linarith [sq_nonneg (A/(y-A))]

theorem kdec (hq : 0 < q) (ha : 0 < A) (hx : A < x) (hy : x ≤ y) :
    K q A y ≤ K q A x := by
  have hy' := hx.trans_le hy
  rw [kfrac hx,kfrac hy']
  gcongr

theorem bpos (hy : 0 < y) (ha : a < y) : 0 < B q a y := by
  unfold B
  positivity

private theorem rpow1 (hy : 0 < y) : y^(1-2*q) = y^(-(2*q))*y := by
  rw [show 1-2*q= -(2*q)+1 by ring,Real.rpow_add_one hy.ne']

private theorem bderiv (hy : 0 < y) (ha : a < y) :
    HasDerivAt (B q a) (-(r q y*K q a y)) y := by
  have hh := (Real.hasDerivAt_rpow_const (p := 1-2*q) (Or.inl hy.ne')).div
    ((hasDerivAt_id' y).sub_const a) (sub_pos.mpr ha).ne'
  have he : - (r q y*K q a y) =
      ((1-2*q)*y^(1-2*q-1)*(y-a)-y^(1-2*q)*1)/(y-a)^2 := by
    unfold r K
    rw [rpow1 hy,show 1-2*q-1= -(2*q) by ring]
    field_simp
    ring
  rw [he]
  exact hh

private theorem blim (hq : 0 < q) : Tendsto (B q a) atTop (nhds 0) := by
  have H : Tendsto (fun y : ℝ => y^(-(2*q))/(1-a*y⁻¹)) atTop (nhds (0/(1-a*0))) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2*q)).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)) (by simp)
  simp only [zero_div] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (max 0 a)] with y hy
  have h0 := (le_max_left 0 a).trans_lt hy
  have ha := (le_max_right 0 a).trans_lt hy
  unfold B
  rw [rpow1 h0,show 1-a*y⁻¹=(y-a)/y by field_simp]
  field_simp


theorem tail (hq : 0 < q) (ha : 0 < A) (hL : A < L) :
    IntegrableOn (fun y => r q y*K q A y) (Ioi L) ∧
    (∫ y in Ioi L, r q y*K q A y) = B q A L := by
  have hh (x : ℝ) (hx : L ≤ x) : HasDerivAt (fun z => -B q A z) (r q x*K q A x) x := by
    have ht := (bderiv (q := q) (ha.trans (hL.trans_le hx)) (hL.trans_le hx)).neg
    rw [neg_neg] at ht
    exact ht
  have hc := (hh L le_rfl).continuousAt.continuousWithinAt (s := Ici L)
  have hd : ∀ x ∈ Ioi L, HasDerivAt (fun z => -B q A z) (r q x*K q A x) x :=
    fun x hx => hh x hx.le
  have hp : ∀ x ∈ Ioi L, 0 ≤ r q x*K q A x := by
    intro x hx
    have hu := hL.trans hx
    have hk := khigh hq ha hu
    exact mul_nonneg (rpos (ha.trans hu)).le (by linarith)
  have he := (blim (a := A) hq).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp he,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp he⟩

private def J (q y : ℝ) := r q y*(delta q y-2*q)

private theorem piece (hq : 0 < a) (hab : a ≤ b) :
    IntegrableOn (J q) (Ioc a b) ∧ (∫ y in Ioc a b, J q y) = B q (-1) b-B q (-1) a := by
  have hcont : ContinuousOn (J q) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro y hy
    have hy0 := hq.trans_le hy.1
    have ht := (Real.hasDerivAt_rpow_const (p := -(2*q)) (Or.inl hy0.ne')).continuousAt
    have he : ContinuousAt (fun x : ℝ => 1+x) y := continuousAt_const.add continuousAt_id
    have hc : ContinuousAt (delta q) y :=
      (continuousAt_const.div he (by linarith)).sub
        (continuousAt_const.div (he.pow 2) (by positivity))
    exact ((ht.div continuousAt_id hy0.ne').mul (hc.sub continuousAt_const)).continuousWithinAt
  have hI : IntervalIntegrable (J q) volume a b := hcont.intervalIntegrable
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hI,?_⟩
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hI
  rw [uIcc_of_le hab]
  intro y hy
  have hy0 := hq.trans_le hy.1
  have ht := bderiv (q := q) hy0 (by linarith : (-1:ℝ)<y)
  rw [K_delta hy0,show -(r q y*(2*q-delta q y))=J q y by unfold J; ring] at ht
  exact ht

theorem split {f : ℝ → ℝ} (ha : a ≤ b) (H : IntegrableOn f (Ioi a)) :
    (∫ y in Ioi a, f y) = (∫ y in Ioc a b, f y) + ∫ y in Ioi b, f y := by
  rw [← Ioc_union_Ioi_eq_Ioi ha]
  exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (H.mono_set (fun _ h => h.1)) (H.mono_set (Ioi_subset_Ioi ha))


private def sec (q h x y : ℝ) :=
  x*y - 1 + 2*q*(1+x)*(1+y)+h*(1+x)^2*(1+y)^2

private theorem dform (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (D q h x - D q h y)*((1+x)^2*(1+y)^2) = (y-x)*sec q h x y := by
  unfold D delta sec
  field_simp
  ring

private theorem dzero : D q h 0 = 2*q := by unfold D delta; ring

private theorem switch (hq : 0 < q) (he : 0 ≤ h) (hn : 0 < n)
    (hc : D q h n ≤ 2*q) (hx : 0 < x) :
    (x < n → D q h n < D q h x) ∧ (n < x → D q h x < D q h n) := by
  have hg : 0 ≤ sec q h 0 n := by
    have hh := dform (q := q) (h := h) (x := 0) le_rfl hn.le
    rw [dzero,sub_zero] at hh
    apply nonneg_of_mul_nonneg_right _ hn
    rw [← hh]
    positivity
  have hg' : sec q h 0 n < sec q h x n := by
    have heq : sec q h x n - sec q h 0 n =
      x*(n+2*q*(1+n)+h*(2+x)*(1+n)^2) := by unfold sec; ring
    apply sub_pos.mp; rw [heq]; positivity
  have hh := dform (q := q) (h := h) hx.le hn.le
  have ha : 0 < (1+x)^2*(1+n)^2 := by positivity
  refine ⟨fun ht => sub_pos.mp (pos_of_mul_pos_left ?_ ha.le),
    fun ht => sub_neg.mp (neg_of_mul_neg_left ?_ ha.le)⟩
  · rw [hh]; exact mul_pos (sub_pos.mpr ht) (hg.trans_lt hg')
  · rw [hh]; exact mul_neg_of_neg_of_pos (sub_neg.mpr ht) (hg.trans_lt hg')

private theorem early (hq : 0 < q) (he : 0 ≤ h) (hx : 0 < x) (hl : x ≤ l) :
    center q h l ≤ D q h x := by
  rcases hl.eq_or_lt with rfl | hl
  · exact min_le_right _ _
  by_cases hlow : D q h x ≤ 2*q
  · exact (min_le_right _ _).trans (((switch hq he hx hlow (hx.trans hl)).2 hl).le)
  exact (min_le_left _ _).trans (le_of_not_ge hlow)

private theorem ddec (hq : 0 < q) (he : 0 ≤ h) (hx : 1 ≤ x) (hy : x ≤ y) :
    D q h y ≤ D q h x := by
  have hx0 : 0 < x := by linarith
  have hy0 := hx0.trans_le hy
  have hh := dform (q := q) (h := h) hx0.le hy0.le
  have hu : 0 ≤ x*y-1 := by nlinarith
  have hs : 0 ≤ sec q h x y := by unfold sec; positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (1+x)^2*(1+y)^2)
  rw [hh]
  exact mul_nonneg (sub_nonneg.mpr hy) hs

private theorem dpos (hq : 0 < q) (hx : 0 < x) : 0 < delta q x := by
  unfold delta
  rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hx, hq, mul_pos hq (show 0 < (1+x)^2 by positivity)]


def mass (q : ℝ) (w : ℝ → ℝ) (y : ℝ) := r q y*w y
def pole (q A : ℝ) (w : ℝ → ℝ) (y : ℝ) := r q y*K q A y*(w y-w A)
def moment (q : ℝ) (w : ℝ → ℝ) (y : ℝ) := mass q w y*delta q y
def first (q : ℝ) (w : ℝ → ℝ) (y : ℝ) := mass q w y*y
def test (q A h d t : ℝ) (w : ℝ → ℝ) (y : ℝ) :=
  r q y*((D q h y-d)*w y+t*K q A y*(w y-w A))

/-- The signed density with its four integrable moments on the positive
    half-line. The one value w A enters the regularized pole term. -/
structure Moments (q A : ℝ) (w : ℝ → ℝ) : Prop where
  m : IntegrableOn (mass q w) (Ioi 0)
  balanced : (∫ y in Ioi 0, mass q w y) = 0
  reg : IntegrableOn (pole q A w) (Ioi 0)
  mom : IntegrableOn (moment q w) (Ioi 0)
  ord : IntegrableOn (first q w) (Ioi 0)

/-- Signs and monotonicity of the normalized circuit minus orbit. No
    endpoint differentiability or specified rate at a saddle is used. -/
structure Switches (A l L : ℝ) (w : ℝ → ℝ) : Prop where
  lpos : 0 < l
  lA : l < A
  AL : A < L
  low : w A < 0
  start : ∀ y ∈ Ioc 0 l, 0 ≤ w y
  box : ∀ y ∈ Icc l L, w A ≤ w y ∧ w y ≤ 0
  decline : AntitoneOn w (Icc l A)

variable {w : ℝ → ℝ}

private theorem eval_test (H : Moments q A w) (h d t : ℝ) :
    IntegrableOn (test q A h d t w) (Ioi 0) ∧
    (∫ y in Ioi 0, test q A h d t w y) =
      (∫ y in Ioi 0, moment q w y) - h*(∫ y in Ioi 0, first q w y)
       +t*(∫ y in Ioi 0, pole q A w y) := by
  have heq : test q A h d t w = fun y =>
      (moment q w y-h*first q w y)-d*mass q w y+t*pole q A w y := by
    funext y
    unfold test pole moment first mass D
    ring
  have hi := H.m.const_mul d
  have hj := H.ord.const_mul h
  have hk := H.reg.const_mul t
  have hf : IntegrableOn (fun y => moment q w y-h*first q w y) (Ioi 0) := H.mom.sub hj
  have hg : IntegrableOn (fun y => moment q w y-h*first q w y-d*mass q w y) (Ioi 0) :=
    hf.sub hi
  rw [heq]
  refine ⟨hg.add hk,?_⟩
  rw [integral_add hg hk,integral_sub hf hi,integral_sub H.mom hj]
  simp only [integral_const_mul,H.balanced,mul_zero,sub_zero]


private theorem edge_low (G : Switches A l L w) (hq : 0 < q) (hu : q < 1/2)
    (he : 0 ≤ h) (ht : 0 < t) (hx : x ∈ Ioc 0 l) :
    0 ≤ test q A h (center q h l) t w x := by
  have hw := G.start x hx
  have ha := G.lpos.trans G.lA
  have hk := kpos hq hu ha hx.1
  have hr := rpos (q := q) hx.1
  have hc := early hq he hx.1 hx.2
  have hv : 0 < w x-w A := by linarith [G.low]
  unfold test
  positivity

private theorem edge_high (H : Moments q A w) (G : Switches A l L w)
    (hq : 0 < q) (hv : ∀ y ∈ Ioi L, 0 ≤ F q A h d t y*w y) :
    -w A*t*B q A L ≤ ∫ y in Ioi L, test q A h d t w y := by
  have ha := G.lpos.trans G.lA
  have hL := ha.trans G.AL
  obtain ⟨hk,hk'⟩ := tail hq ha G.AL
  have hi := (eval_test H h d t).1.mono_set (Ioi_subset_Ioi hL.le)
  calc
    _ = ∫ y in Ioi L, (-w A*t)*(r q y*K q A y) := by rw [integral_const_mul,hk']
    _ ≤ _ := by
      refine setIntegral_mono_on (hk.const_mul _) hi measurableSet_Ioi ?_
      intro y hy
      have hr := mul_nonneg (rpos (q := q) (hL.trans hy)).le (hv y hy)
      unfold test F at *
      linarith only [hr]

private theorem center_low (G : Switches A l L w) (hq : 0 < q) (hu : q < 1/2)
    (he : 0 ≤ h) (ht : 0 < t) (hd : D q h l ≤ 2*q) (hx : x ∈ Ioc l L) :
    0 ≤ test q A h (center q h l) t w x := by
  have ha := G.lpos.trans G.lA
  have hx0 := G.lpos.trans hx.1
  have hd' := (switch hq he G.lpos hd hx0).2 hx.1
  obtain ⟨hlo,hhi⟩ := G.box x ⟨hx.1.le,hx.2⟩
  have hm := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hd'.le) hhi
  unfold test center
  rw [min_eq_right hd]
  exact mul_nonneg (rpos hx0).le (add_nonneg hm
    (mul_nonneg (mul_nonneg ht.le (kpos hq hu ha hx0)) (sub_nonneg.mpr hlo)))

/-- Pointwise substitute for integration by parts. No derivatives of
    the normalized weight are used. -/
private theorem optimize (G : Switches A l L w) (hq : 0 < q) :
    ∃ s ∈ Icc l A, ∀ y ∈ Icc l A, w s*J q y ≤ w y*J q y := by
  let u := 1/(2*q)-1
  let s := max l (min A u)
  have hs : s ∈ Icc l A := ⟨le_max_left _ _,max_le G.lA.le (min_le_left _ _)⟩
  refine ⟨s,hs,?_⟩
  intro y hy
  have hy0 := G.lpos.trans_le hy.1
  have hf : J q y = (r q y*y*(2*q)/(1+y)^2)*(u-y) := by
    unfold J delta u
    field_simp
    ring
  have he : 0 < r q y*y*(2*q)/(1+y)^2 := by have hr := rpos (q := q) hy0; positivity
  rw [hf]
  rcases le_total y u with hlo | hhi
  · have hx : y ≤ s := (le_min hy.2 hlo).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (G.decline hy hs hx) (mul_nonneg he.le (sub_nonneg.mpr hlo))
  have hx : s ≤ y := max_le hy.1 ((min_le_right _ _).trans hhi)
  exact mul_le_mul_of_nonpos_right (G.decline hs hy hx)
    (mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr hhi))


private theorem center_left (H : Moments q A w) (G : Switches A l L w)
    (hq : 0 < q) (hu : q < 1/2) (he : 0 ≤ h) :
    w A*B q (-1) A ≤ ∫ y in Ioc l A, test q A h (2*q) 1 w y := by
  have hA := G.lpos.trans G.lA
  obtain ⟨s,hs,ht⟩ := optimize G hq
  obtain ⟨hb,hb'⟩ := piece (q := q) G.lpos G.lA.le
  have hp := G.box s ⟨hs.1,hs.2.trans G.AL.le⟩
  have hi := (eval_test H h (2*q) 1).1.mono_set
    (show Ioc l A ⊆ Ioi 0 from fun _ hx => G.lpos.trans hx.1)
  calc
    _ ≤ w s*(B q (-1) A-B q (-1) l) := by
      have hp1 := bpos (q := q) hA (show (-1:ℝ)<A by linarith)
      have hp2 := bpos (q := q) G.lpos (show (-1:ℝ)<l by linarith [G.lpos])
      nlinarith only [mul_le_mul_of_nonneg_right hp.1 hp1.le,
        mul_nonpos_of_nonpos_of_nonneg hp.2 hp2.le]
    _ = ∫ y in Ioc l A, w s*J q y := by rw [integral_const_mul,hb']
    _ ≤ _ := by
      refine setIntegral_mono_on (hb.const_mul _) hi measurableSet_Ioc ?_
      intro y hy
      refine (ht y ⟨hy.1.le,hy.2⟩).trans ?_
      have hy0 := G.lpos.trans hy.1
      obtain ⟨hc,hc'⟩ := G.box y ⟨hy.1.le,hy.2.trans G.AL.le⟩
      have hr := (rpos (q := q) hy0).le
      have hk := kpos hq hu hA hy0
      have h₁ := mul_nonneg (mul_nonneg hr hk) (sub_nonneg.mpr hc)
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hr he) hy0.le) hc'
      unfold test D J
      linarith only [h₁,h₂]

private theorem center_right (H : Moments q A w) (G : Switches A l L w)
    (he : 0 ≤ h) (hv : ∀ y ∈ Ioc A L, 0 ≤ F q A h (2*q) 1 y) :
    w A*(B q (-1) L-B q (-1) A) ≤ ∫ y in Ioc A L, test q A h (2*q) 1 w y := by
  have hA := G.lpos.trans G.lA
  obtain ⟨hb,hb'⟩ := piece (q := q) hA G.AL.le
  have hi := (eval_test H h (2*q) 1).1.mono_set
    (show Ioc A L ⊆ Ioi 0 from fun _ hx => hA.trans hx.1)
  calc
    _ = ∫ y in Ioc A L, w A*J q y := by rw [integral_const_mul,hb']
    _ ≤ _ := by
      refine setIntegral_mono_on (hb.const_mul _) hi measurableSet_Ioc ?_
      intro y hy
      have hy0 := hA.trans hy.1
      have hc := (G.box y ⟨G.lA.le.trans hy.1.le,hy.2⟩).1
      have hr := (rpos (q := q) hy0).le
      have h₁ := mul_nonneg (mul_nonneg hr (hv y hy)) (sub_nonneg.mpr hc)
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hr he) hy0.le) G.low.le
      unfold F D at h₁
      unfold J test D
      linarith only [h₁,h₂]


theorem positive (H : Moments q A w) (G : Switches A l L w)
    (hq : 0 < q) (hu : q < 1/2) (he : 0 ≤ h) (ht : 0 < t)
    (ht' : center q h l=2*q → t=1)
    (hj : ∀ y ∈ Ioc A L, 0 ≤ F q A h (center q h l) t y)
    (hk : ∀ y ∈ Ioi L, 0 ≤ F q A h (center q h l) t y*w y) :
    0 < (∫ y in Ioi 0, moment q w y) - h*(∫ y in Ioi 0, first q w y)
       +t*(∫ y in Ioi 0, pole q A w y) := by
  have ha := G.lpos.trans G.lA
  have hL := ha.trans G.AL
  have hpos := bpos (q := q) hL G.AL
  have hl0 := G.low
  let f := test q A h (center q h l) t w
  obtain ⟨hi,hI⟩ := eval_test H h (center q h l) t
  rw [← hI,split G.lpos.le hi]
  have start : 0 ≤ ∫ y in Ioc 0 l, f y :=
    setIntegral_nonneg measurableSet_Ioc (fun _ h => edge_low G hq hu he ht h)
  refine add_pos_of_nonneg_of_pos start ?_
  have ends := edge_high H G hq hk
  have hm := hi.mono_set (Ioi_subset_Ioi G.lpos.le)
  rcases le_total (D q h l) (2*q) with hlo | hhi
  · rw [split (G.lA.le.trans G.AL.le) hm]
    have low : 0 ≤ ∫ y in Ioc l L, f y :=
      setIntegral_nonneg measurableSet_Ioc (fun _ h => center_low G hq hu he ht hlo h)
    have top : 0 < -w A*t*B q A L := mul_pos (mul_pos (neg_pos.mpr hl0) ht) hpos
    exact add_pos_of_nonneg_of_pos low (top.trans_le ends)
  have hh : center q h l = 2*q := min_eq_left hhi
  have ht1 := ht' hh
  rw [split G.lA.le hm,split G.AL.le (hi.mono_set (Ioi_subset_Ioi ha.le))]
  rw [hh,ht1] at hj ends ⊢
  have hl := center_left H G hq hu he
  have hr := center_right H G he hj
  have gap : B q (-1) L < B q A L := by
    unfold B
    gcongr
    · exact sub_pos.mpr G.AL
    linarith
  linarith only [hl,hr,ends,mul_pos (neg_pos.mpr hl0) (sub_pos.mpr gap)]

/-- No final sign reversal at infinity. -/
theorem mixed (H : Moments q A w) (G : Switches A l L w) (hq : 0 < q) (hu : q < 1/2)
    (hp : ∀ y ∈ Ioi L, 0 ≤ w y) :
    0 < (∫ y in Ioi 0, moment q w y) + ∫ y in Ioi 0, pole q A w y := by
  have ha := G.lpos.trans G.lA
  have hv (x : ℝ) (hx : A < x) : 0 ≤ F q A 0 (center q 0 l) 1 x := by
    have hl : center q 0 l ≤ 2*q := min_le_left _ _
    unfold F D
    linarith only [dpos hq (ha.trans hx),hl,khigh hq ha hx]
  have h := positive H G hq hu (h := 0) (t := 1) le_rfl one_pos (fun _ => rfl)
    (fun x hx => hv x hx.1) (fun x hx => mul_nonneg (hv x (G.AL.trans hx)) (hp x hx))
  simpa only [zero_mul,one_mul,sub_zero] using h


private theorem tilt_pos (hq : 0 < q) (ha : 0 < A) (hn : A < n) : 0 < tilt q A n := by
  unfold tilt
  exact div_pos (by linarith [khigh hq ha hn,dpos hq (ha.trans hn)]) (ha.trans hn)

private theorem tilt_value (hn : 0 < n) : D q (tilt q A n) n = 2*q-K q A n := by
  unfold D tilt
  field_simp
  ring

private theorem frat (hq : 0 < q) (ha : 0 < A) (hl : 0 < l) (hl' : l < n) (hn : A < n) :
    0 < fraction q A l n ∧ fraction q A l n ≤ 1 ∧
    (center q (tilt q A n) l=2*q → fraction q A l n=1) ∧
    F q A (tilt q A n) (center q (tilt q A n) l) (fraction q A l n) n = 0 := by
  have he := tilt_pos hq ha hn
  have hn0 := ha.trans hn
  have hk := khigh hq ha hn
  have ht := tilt_value (q := q) (A := A) hn0
  have hk' : 0 < K q A n := by linarith
  have ht' : D q (tilt q A n) n < 2*q := by linarith
  have hl0 := (switch hq he.le hn0 ht'.le hl).1 hl'
  have hh : D q (tilt q A n) n < center q (tilt q A n) l := lt_min ht' hl0
  have hc : center q (tilt q A n) l ≤ 2*q := min_le_left _ _
  unfold fraction
  refine ⟨div_pos (sub_pos.mpr hh) hk',(div_le_one hk').mpr (by linarith),?_,?_⟩
  · intro h; rw [h,ht]; field_simp; ring
  unfold F; rw [div_mul_cancel₀ _ hk'.ne']; ring

private theorem signs (G : Switches A l L w) (hq : 0 < q) (ha : 1 ≤ A) (hn : L < n) :
    let h := tilt q A n
    let d := center q h l
    let t := fraction q A l n
    (∀ x ∈ Ioc A n, 0 ≤ F q A h d t x) ∧ (∀ x ∈ Ioi n, F q A h d t x ≤ 0) := by
  intro h d t
  have ha0 := G.lpos.trans G.lA
  have hAn := G.AL.trans hn
  obtain ⟨ht,_,_,h1⟩ := frat hq ha0 G.lpos (G.lA.trans hAn) hAn
  change F q A h d t n = 0 at h1
  have hh : AntitoneOn (F q A h d t) (Ioi A) := by
    intro x hx y _ hxy
    unfold F
    exact add_le_add (sub_le_sub_right (ddec hq (tilt_pos hq ha0 hAn).le (ha.trans hx.le) hxy) _)
      (mul_le_mul_of_nonneg_left (kdec hq ha0 hx hxy) ht.le)
  exact ⟨fun x hx => h1.symm.trans_le (hh hx.1 hAn hx.2),
    fun x hx => (hh hAn (hAn.trans hx) hx.le).trans_eq h1⟩

theorem final_switch (H : Moments q A w) (G : Switches A l L w)
    (hq : 0 < q) (hu : q < 1/2) (ha : 1 ≤ A) (hn : L < n)
    (hp : ∀ y ∈ Ioc L n, 0 ≤ w y) (hm : ∀ y ∈ Ioi n, w y ≤ 0) :
    0 < (∫ y in Ioi 0, moment q w y) - tilt q A n*(∫ y in Ioi 0, first q w y)
       + fraction q A l n*(∫ y in Ioi 0, pole q A w y) := by
  have ha0 := G.lpos.trans G.lA
  have hn' := G.AL.trans hn
  obtain ⟨ht,_,hc,_⟩ := frat hq ha0 G.lpos (G.lA.trans hn') hn'
  obtain ⟨hj,hk⟩ := signs G hq ha hn
  refine positive H G hq hu (tilt_pos hq ha0 hn').le ht hc
    (fun x hx => hj x ⟨hx.1,hx.2.trans hn.le⟩) ?_
  intro x hx
  rcases le_or_gt x n with h1 | h1
  · exact mul_nonneg (hj x ⟨G.AL.trans hx,h1⟩) (hp x ⟨hx,h1⟩)
  exact mul_nonneg_of_nonpos_of_nonpos (hk x h1) (hm x h1)


/-- If the normalized section difference is nonnegative there is only
    the terminal switch, and the pole is unnecessary. -/
theorem single_switch (H : Moments q A w) (hq : 0 < q) (hn : 0 < n)
    (hd : delta q n ≤ 2*q)
    (hp : ∀ y ∈ Ioc 0 n, 0 ≤ w y) (hm : ∀ y ∈ Ioi n, w y ≤ 0)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ n) (hnz : ∀ y ∈ Ioo a b, 0 < w y) :
    0 < ∫ y in Ioi 0, moment q w y := by
  have ht : D q 0 n ≤ 2*q := by simpa [D] using hd
  let f := test q A 0 (D q 0 n) 0 w
  obtain ⟨hi,hval⟩ := eval_test H 0 (D q 0 n) 0
  simp only [zero_mul,sub_zero,add_zero] at hval
  rw [← hval]
  have hsign (y : ℝ) (hy : 0 < y) := switch hq le_rfl hn ht hy
  have hf (y : ℝ) : f y = r q y*((D q 0 y-D q 0 n)*w y) := by simp [f,test]
  have hmn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 ≤ f y
    rw [hf]
    refine mul_nonneg (rpos hy).le ?_
    rcases lt_trichotomy y n with h | rfl | h
    · exact mul_nonneg (sub_nonneg.mpr ((hsign y hy).1 h).le) (hp y ⟨hy,h.le⟩)
    · simp
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((hsign y hy).2 h).le) (hm y h)
  apply (integral_pos_iff_support_of_nonneg_ae hmn hi).mpr
  have hh : Ioo a b ⊆ Function.support f := by
    intro y hy
    have hy0 := ha.trans_lt hy.1
    have hr := rpos (q := q) hy0
    have hd' := (hsign y hy0).1 (hy.2.trans_le hb)
    have hs := hnz y hy
    change f y ≠ 0
    rw [hf]
    positivity
  refine lt_of_lt_of_le ?_ (measure_mono hh)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo a b ⊆ Ioi 0 from fun _ h => ha.trans_lt h.1),
    Real.volume_Ioo,ENNReal.ofReal_pos]
  exact sub_pos.mpr hab


/-- Sufficient separation for taking out the affine part of the test. -/
theorem tilt_bound (hq : 0 < q) (hu : q < 1/2) (hA : 1 ≤ A) (hn : 2*A ≤ n) :
    0 < tilt q A n ∧ tilt q A n ≤ 8*A/n^2 := by
  have ha : 0 < A := by linarith
  have hn' : A < n := by linarith
  have hn0 := ha.trans hn'
  have hd : delta q n ≤ 2*A/n := by
    unfold delta
    refine (sub_le_self _ (by positivity)).trans ?_
    apply div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have hr := sub_pos.mpr hn'
  have hx : 0 ≤ A/(n-A) := by positivity
  have hx' : A/(n-A) ≤ 1 := (div_le_one hr).2 (by linarith)
  have hy : A/(n-A) ≤ 2*A/n := by
    apply (div_le_div_iff₀ hr hn0).mpr
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hn)]
  have hk : K q A n-2*q ≤ 3*(2*A/n) := by
    rw [kfrac hn']
    nlinarith only [hy,mul_nonneg hx (sub_nonneg.mpr hx'),
      mul_nonneg hx (show 0 ≤ 1-2*q by linarith)]
  refine ⟨tilt_pos hq ha hn',?_⟩
  unfold tilt
  rw [show 8*A/n^2 = 4*(2*A/n)/n by ring]
  exact div_le_div_of_nonneg_right (by linarith) hn0.le

def b₁ (q A α β θ : ℝ) := (A-1)*θ/q+(α+β)/(1-q)
def dA (q A : ℝ) := A/(q*(1-q))-1/(q*(1+q))
def dminus (q A : ℝ) := A/(q*(1+q))-1/(q*(1-q))
def adjusted (q A α β θ h t : ℝ) :=
  (t*b₁ q A α β θ+h*α*dA q A)/(b₁ q A α β θ-h*β*dminus q A)

/-- The identity for the difference of the two first moments,
    with pole equal to minus the difference of S₀. -/
structure Pressure (q A α β θ : ℝ) (w : ℝ → ℝ) : Prop where
  apos : 0 < α
  bpos : 0 < β
  th : 0 ≤ θ
  qpos : 0 < q
  qhi : q < 1/2
  Apos : 1+q < (1-q)*A
  balance : b₁ q A α β θ*(∫ y in Ioi 0, first q w y) =
    β*dminus q A*(∫ y in Ioi 0, moment q w y) - α*dA q A*(∫ y in Ioi 0, pole q A w y)

variable {α β θ : ℝ}

private theorem Pressure.big (P : Pressure q A α β θ w) : 1 < A := by
  by_contra! h
  have hk : 0 ≤ 1-q := by linarith [P.qhi]
  nlinarith only [mul_nonneg hk (sub_nonneg.mpr h),P.qpos,P.Apos]

private theorem Pressure.bounds (P : Pressure q A α β θ w) :
    0 < b₁ q A α β θ ∧ 0 < dA q A ∧ 0 < dminus q A ∧
    (α*dA q A+β*dminus q A)*q ≤ A*b₁ q A α β θ := by
  have ha := P.apos
  have hb := P.bpos
  have hA := P.big
  have hq := P.qpos
  have ht := P.th
  have hk : 0 < 1-q := by linarith [P.qhi]
  have hp : 0 < q*(1-q) := by positivity
  have hu : 0 < q*(1+q) := by positivity
  have hd : dminus q A ≤ dA q A := by
    unfold dminus dA
    gcongr <;> linarith
  have hc : 0 < dminus q A := by
    unfold dminus
    rw [sub_pos,div_lt_div_iff₀ hp hu]
    nlinarith only [mul_pos hq (sub_pos.mpr P.Apos)]
  have hf : (α+β)/(1-q) ≤ b₁ q A α β θ := by
    unfold b₁
    have : 0 ≤ (A-1)*θ/q := by positivity
    linarith
  refine ⟨lt_of_lt_of_le (by positivity) hf,hc.trans_le hd,hc,?_⟩
  have he : dA q A ≤ A/(q*(1-q)) := sub_le_self _ (by positivity)
  calc
    _ ≤ (α*(A/(q*(1-q)))+β*(A/(q*(1-q))))*q := by
      have hh := hd.trans he
      gcongr
    _ = A*((α+β)/(1-q)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (by linarith)


private theorem absorb {p m u g c e t x y z : ℝ}
    (hp : 0 < p) (hu : 0 < u) (he : 0 < e)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : 0 < g)
    (hb : (m+u)*g ≤ c*p) (hc : e*c ≤ g/2)
    (hident : p*x = m*y-u*z) (hh : 0 < y-e*x+t*z) :
    let f := (t*p+e*u)/(p-e*m)
    0 < f ∧ f ≤ 2 ∧ 0 < y+f*z := by
  have hs : e*(m+u) ≤ p/2 := by
    apply le_of_mul_le_mul_right _ hg
    nlinarith only [mul_le_mul_of_nonneg_left hb he.le,mul_le_mul_of_nonneg_right hc hp.le]
  have hd : 0 < p-e*m := by nlinarith only [hp,hs,mul_pos he hu]
  refine ⟨div_pos (by positivity) hd,(div_le_iff₀ hd).mpr ?_,?_⟩
  · nlinarith only [hs,mul_pos he hu,mul_le_mul_of_nonneg_right ht' hp.le]
  apply pos_of_mul_pos_left _ hd.le
  have hr : (y + (t*p+e*u)/(p-e*m)*z)*(p-e*m) = p*(y-e*x+t*z) := by
    calc
      _ = p*y - e*(m*y-u*z) + p*t*z := by field_simp; ring
      _ = _ := by rw [← hident]; ring
  rw [hr]
  exact mul_pos hp hh

/-- The pressure mixture used at a finite outer loop. The explicit
    bound is a sufficient condition on the last switch, independent
    of both turn heights and of the sizes of the residues. -/
theorem finite_loop (H : Moments q A w) (G : Switches A l L w)
    (P : Pressure q A α β θ w) (hn : L < n) (hfar : 16*A^2 ≤ q*n^2)
    (hp : ∀ y ∈ Ioc L n, 0 ≤ w y) (hm : ∀ y ∈ Ioi n, w y ≤ 0) :
    let t := adjusted q A α β θ (tilt q A n) (fraction q A l n)
    0 < t ∧ t ≤ 2 ∧ 0 < (∫ y in Ioi 0, moment q w y)+t*(∫ y in Ioi 0, pole q A w y) := by
  have hq := P.qpos
  have hu := P.qhi
  have ha := G.lpos.trans G.lA
  have hAn := G.AL.trans hn
  have hn0 := ha.trans hAn
  have hn2 : 2*A ≤ n := by
    by_contra! hh
    have hk : q*n^2 < n^2 := by nlinarith only [mul_pos (by linarith : 0 < 1-q) (sq_pos_of_pos hn0)]
    nlinarith only [hfar,hk,mul_pos (sub_pos.mpr hh) (show 0 < 2*A+n by positivity)]
  obtain ⟨he,he'⟩ := tilt_bound hq hu P.big.le hn2
  have he'' : tilt q A n*A ≤ q/2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn0)
    have hz := (le_div_iff₀ (sq_pos_of_pos hn0)).mp he'
    nlinarith only [hfar,mul_le_mul_of_nonneg_left hz ha.le]
  obtain ⟨ht,ht',_⟩ := frat hq ha G.lpos (G.lA.trans hAn) hAn
  obtain ⟨hb,hc,hd,hr⟩ := P.bounds
  rw [add_comm (α*dA q A)] at hr
  have hv := absorb hb (mul_pos P.apos hc) he ht ht' hq hr he''
    P.balance (final_switch H G hq hu P.big.le hn hp hm)
  simpa only [adjusted,mul_assoc] using hv

end ChamberLoopBarrier

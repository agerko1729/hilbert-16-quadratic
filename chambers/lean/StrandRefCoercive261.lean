/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberCoercive.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefLoopBarrier261
import FourCycles.OrderedFour
import StrandRefCritical261
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
open Set
namespace ChamberCoercive


/- At a critical pair, escape estimates for the two positive-index
   mechanical charts. The signs of the original quadratic coefficient
   need not agree. The constants are given before any estimate is used. -/

def k (q : ℝ) := 1-q
def m (q : ℝ) := k q/q
def U (q x : ℝ) := x^((k q)⁻¹)
def c (q : ℝ) := m q/U q 4
def C (q : ℝ) := 4/c q+16
def c₁ (θ B : ℝ) := 8*B/θ
def H (q θ B : ℝ) := (1+q)*((c₁ θ B)^(k q)/(k q)+1/q+1)
def lo (q θ B : ℝ) := (H q θ B)^(-((1+q)⁻¹))
def X (q A : ℝ) := k q*A-1-q
def R (q A α β θ : ℝ) := (α+β+(A-1)*k q*θ/q)/U q (X q A)
def V (q A y : ℝ) := y^(k q)/(k q)+(A-1)/q*y^(-q)+A/(1+q)*y^(-1-q)
def J (q y : ℝ) := y^(k q)/(1+y)
def gap (q l n : ℝ) := (J q n-J q l)/(n^(k q)-l^(k q))
def pole (q A l n : ℝ) := (n^(k q)/(n-A)+l^(k q)/(A-l))/(n^(k q)-l^(k q))

structure Large (q A : ℝ) : Prop where
  q0 : 0 < q
  q1 : q < 1/3
  A0 : 8 ≤ A
  Am : 2*m q ≤ A
  hq : 4*(1+q)*(m q)^q ≤ A^q
  hk : 4/(c q*Real.sqrt q) ≤ A^(q/k q)

structure Higher (q A θ B : ℝ) : Prop where
  B0 : 0 < B
  ha : 32*B/θ ≤ A^(2-(k q)⁻¹)
  hs : (1+m q)*(c q)^(-q)*(lo q θ B)^(-(k q)) ≤ A^(q/k q)

structure Pair (q A α β θ l n : ℝ) : Prop where
  a0 : 0 < α
  b0 : 0 < β
  t0 : 0 < θ
  l0 : 0 < l
  lm : l < m q
  An : A < n
  height : V q A l = V q A n
  force : θ*(n^(k q)-l^(k q)) =
    β*(J q n-J q l)+α*(n^(k q)/(n-A)+l^(k q)/(A-l))

variable {q A α β θ l n B y : ℝ}

namespace Large
variable (p : Large q A)
include p

private theorem Apos : 0 < A := by linarith [p.A0]
private theorem A1 : 1 ≤ A := by linarith [p.A0]
private theorem kpos : 0 < k q := by unfold k; linarith [p.q1]
private theorem mpos : 0 < m q := div_pos p.kpos p.q0
private theorem cpos : 0 < c q := div_pos p.mpos (by unfold U; positivity)
private theorem Cpos : 0 < C q := by have h := p.cpos; unfold C; positivity
private theorem Xpos : 0 < X q A := by
  unfold X k
  have h : 2/3 ≤ 1-q := by linarith [p.q1]
  nlinarith only [p.A0,p.q1,mul_nonneg p.Apos.le (sub_nonneg.mpr h)]
private theorem powU (hy : 0 < y) : (U q y)^(k q) = y :=
  Real.rpow_inv_rpow hy.le p.kpos.ne'

private theorem Ueq : U q A = A*A^(q/k q) := by
  unfold U
  rw [show (k q)⁻¹ = 1+q/k q by field_simp [p.kpos.ne']; unfold k; ring,
    Real.rpow_add p.Apos, Real.rpow_one]

private theorem Upow : (U q A)^q = A^(q/k q) := by
  unfold U; rw [← Real.rpow_mul p.Apos.le]; congr 1; ring

private theorem Usq : U q A ≤ A^2 := by
  have h : (k q)⁻¹ ≤ (2 : ℝ) := by
    rw [← one_div,div_le_iff₀ p.kpos]; unfold k; linarith [p.q1]
  simpa [U] using Real.rpow_le_rpow_of_exponent_le p.A1 h

private theorem far : 4*A/Real.sqrt q ≤ c q*U q A := by
  have hs := Real.sqrt_pos.mpr p.q0
  have hi := (div_le_iff₀ (mul_pos p.cpos hs)).mp p.hk
  rw [p.Ueq,div_le_iff₀ hs]
  nlinarith only [mul_le_mul_of_nonneg_left hi p.Apos.le]

private theorem mlt : m q < A := by linarith [p.mpos,p.Am]

end Large

private theorem Upos (hy : 0 < y) : 0 < U q y := Real.rpow_pos_of_pos hy _

private theorem half (p : Large q A) (h : Pair q A α β θ l n) :
    0 < l ∧ 2*l ≤ A ∧ 0 < n := by
  exact ⟨h.l0, by linarith [p.Am,h.lm],p.Apos.trans h.An⟩

private theorem powfac (hy : 0 < y) : y^(k q) = y*y^(-q) := by
  rw [show k q = 1+(-q) by unfold k; ring,Real.rpow_add hy,Real.rpow_one]

private theorem powquot (hy : 0 < y) : y^(k q) = y/y^q := by
  rw [k,Real.rpow_sub hy,Real.rpow_one]


private theorem height_max (p : Large q A) (h : Pair q A α β θ l n) :
    V q A n ≤ n^(k q)/(k q)+(1/q+1)*A^(k q) := by
  have ha := p.Apos
  have hq := p.q0
  have hk := p.kpos
  have hn := ha.trans h.An
  have hd := Real.rpow_le_rpow_of_nonpos ha h.An.le (neg_nonpos.mpr hq.le)
  have he := (Real.rpow_le_rpow_of_exponent_le (p.A1.trans h.An.le)
    (show -1-q ≤ -q by linarith)).trans hd
  have hu : A/(1+q) ≤ A := (div_le_self ha.le (by linarith))
  have hv : 0 ≤ (A-1)/q := div_nonneg (sub_nonneg.mpr p.A1) hq.le
  calc
    V q A n ≤ n^(k q)/(k q)+A/q*A^(-q)+A*A^(-q) := by
      unfold V
      gcongr
      linarith
    _ = _ := by rw [powfac ha]; ring

private theorem power_far (p : Large q A) (h : Pair q A α β θ l n) :
    A*(m q)^(k q)/4 ≤ n^(k q) := by
  have ha := p.Apos
  have hm := p.mpos
  have hl := h.l0
  have hq := p.q0
  have hk := p.kpos
  have ha' : A/2 ≤ A-1 := by linarith [p.A0]
  have he : (A/2)/q*(m q)^(-q) ≤ V q A l := by
    have ht := Real.rpow_le_rpow_of_nonpos hl h.lm.le (neg_nonpos.mpr hq.le)
    calc
      _ ≤ (A-1)/q*l^(-q) := mul_le_mul (by gcongr) ht (by positivity)
        (div_nonneg (sub_nonneg.mpr p.A1) hq.le)
      _ ≤ _ := by
        unfold V
        have hi : 0 < l^(k q)/(k q) := by positivity
        have hj : 0 < A/(1+q)*l^(-1-q) := by positivity
        linarith
  have hpow : 4*(1+q)*A^(-q) ≤ (m q)^(-q) := by
    rw [Real.rpow_neg ha.le,Real.rpow_neg hm.le,← div_eq_mul_inv,← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa using p.hq
  have hb : (1/q+1)*A^(k q) ≤ (A/4)/q*(m q)^(-q) := by
    rw [powfac ha]
    calc
      _ = (A/4)/q*(4*(1+q)*A^(-q)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hv := height_max p h
  rw [h.height] at he
  have hz : (A/4)/q*(m q)^(-q) ≤ n^(k q)/(k q) := by
    rw [show A/2/q = 2*(A/4/q) by ring] at he
    linarith only [he,hv,hb]
  rw [powfac hm]
  have hc := (le_div_iff₀ hk).mp hz
  convert hc using 1
  unfold m
  ring

theorem far (p : Large q A) (h : Pair q A α β θ l n) :
    4*A/Real.sqrt q ≤ c q*U q A ∧ c q*U q A ≤ n ∧ 16*A^2 ≤ q*n^2 ∧ 2*A ≤ n := by
  obtain ⟨hl,_,hn⟩ := half p h
  have hp := p.Apos
  have hq := p.q0
  have hs := Real.sqrt_pos.mpr hq
  have hs' : Real.sqrt q ≤ 1 := by nlinarith [Real.sq_sqrt hq.le,p.q1]
  have he : c q*U q A ≤ n := by
    apply (Real.rpow_le_rpow_iff (mul_pos p.cpos (Upos hp)).le hn.le p.kpos).mp
    rw [Real.mul_rpow p.cpos.le (Upos hp).le,p.powU hp,c,
      Real.div_rpow p.mpos.le (Upos (by norm_num : (0:ℝ)<4)).le,p.powU (by norm_num)]
    linarith only [power_far p h]
  have h1 := (div_le_iff₀ hs).mp (p.far.trans he)
  refine ⟨p.far,he,?_,by nlinarith only [h1,mul_le_mul_of_nonneg_left hs' hn.le,hp]⟩
  calc
    _ = (4*A)^2 := by ring
    _ ≤ (n*Real.sqrt q)^2 := by gcongr
    _ = _ := by rw [mul_pow,Real.sq_sqrt hq.le]; ring


private theorem denominator (p : Large q A) (h : Pair q A α β θ l n) :
    n^(k q)/2 ≤ n^(k q)-l^(k q) ∧ l^(k q) ≤ 4*n^(k q)/A := by
  have hk := p.kpos
  have hl := h.l0
  have ht := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hl.le h.lm.le hk.le) p.Apos.le
  have hh := power_far p h
  have hi := mul_le_mul_of_nonneg_right p.A0 (show 0 ≤ l^(k q) by positivity)
  constructor
  · linarith only [ht,hh,hi]
  exact (le_div_iff₀ p.Apos).mpr (by linarith only [ht,hh])

private theorem divided (p : Large q A) (h : Pair q A α β θ l n) :
    θ = β*gap q l n+α*pole q A l n := by
  have hl := (denominator p h).1
  have hn := p.Apos.trans h.An
  have hv := Real.rpow_pos_of_pos hn (k q)
  have hw : 0 < n^(k q)-l^(k q) := by linarith
  unfold gap pole
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,eq_div_iff hw.ne']
  exact h.force

theorem estimates (p : Large q A) (h : Pair q A α β θ l n) :
    gap q l n ≤ 2/n ∧ pole q A l n ≤ 4/n+16/A^2 ∧
      4/n+16/A^2 ≤ C q/U q A := by
  have hk := p.kpos
  obtain ⟨hl,hlA,hn⟩ := half p h
  have ha := p.Apos
  have hs := p.cpos
  have ht := Upos (q := q) ha
  obtain ⟨_,hn1,_,hn2⟩ := far p h
  obtain ⟨hd,hz⟩ := denominator p h
  have hv : 0 < n^(k q) := by positivity
  have hi : 0 < l^(k q) := by positivity
  have hh : 0 < n^(k q)-l^(k q) := by linarith
  have hnl : n/2 ≤ n-A := by linarith
  have hal : A/2 ≤ A-l := by linarith
  refine ⟨?_,?_,?_⟩
  · unfold gap J
    calc
      _ ≤ (n^(k q)/n)/(n^(k q)/2) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hd
        refine (sub_le_self _ (by positivity)).trans ?_
        gcongr
        linarith
      _ = _ := by field_simp
  · unfold pole
    calc
      _ ≤ (n^(k q)/(n/2)+(4*n^(k q)/A)/(A/2))/(n^(k q)/2) := by gcongr
      _ = _ := by field_simp; ring
  calc
    _ ≤ 4/(c q*U q A)+16/U q A := by have hh := p.Usq; gcongr
    _ = _ := by unfold C; field_simp

private theorem combined (p : Large q A) (h : Pair q A α β θ l n) :
    θ ≤ (α+β)*(4/n+16/A^2) := by
  obtain ⟨h₁,h₂,_⟩ := estimates p h
  have hn := p.Apos.trans h.An
  have h₃ : 2/n ≤ 4/n+16/A^2 :=
    (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hn.le).trans (le_add_of_nonneg_right (by positivity))
  rw [divided p h]
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans h₃) h.b0.le,
    mul_le_mul_of_nonneg_left h₂ h.a0.le]


private theorem restriction (p : Large q A) (h : Pair q A α β θ l n) :
    (α+β)/U q A ≤ R q A α β θ := by
  have hx0 := p.Xpos
  have hx1 : X q A ≤ A := by
    unfold X k
    nlinarith [mul_pos p.Apos p.q0,p.q0]
  have hU : U q (X q A) ≤ U q A :=
    Real.rpow_le_rpow hx0.le hx1 (inv_nonneg.mpr p.kpos.le)
  have hi : 0 ≤ (A-1)*k q*θ/q := div_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr p.A1) p.kpos.le) h.t0.le) p.q0.le
  unfold R
  exact div_le_div₀ (by linarith [h.a0,h.b0]) (by linarith) (Upos hx0) hU

theorem lower (p : Large q A) (h : Pair q A α β θ l n) :
    θ/C q ≤ (α+β)/U q A ∧ (α+β)/U q A ≤ R q A α β θ := by
  refine ⟨?_,restriction p h⟩
  rw [div_le_iff₀ p.Cpos,div_mul_eq_mul_div,mul_div_assoc]
  exact (combined p h).trans
    (mul_le_mul_of_nonneg_left (estimates p h).2.2 (add_pos h.a0 h.b0).le)

private theorem mfar (p : Large q A) (h : Pair q A α β θ l n) (w : Higher q A θ B)
    (hu : R q A α β θ ≤ B) : n ≤ c₁ θ B*U q A := by
  have hA := p.Apos
  have hU := Upos (q := q) hA
  have hn := hA.trans h.An
  have hk := p.kpos
  have hθ := h.t0
  have hs := (div_le_iff₀ hU).mp ((restriction p h).trans hu)
  have hc : 32*B*U q A ≤ A^2*θ := by
    have hi := w.ha
    rw [Real.rpow_sub hA,Real.rpow_two] at hi
    exact (div_le_div_iff₀ hθ hU).mp hi
  have hv : (α+β)*(16/A^2) ≤ θ/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hA)]
    linarith only [hc,hs]
  have hj := combined p h
  have hl : θ/2 ≤ 4*(α+β)/n := by
    rw [mul_add,← mul_div_assoc,mul_comm (α+β) 4] at hj
    linarith only [hj,hv]
  unfold c₁
  rw [div_mul_eq_mul_div,le_div_iff₀ hθ]
  nlinarith only [hs,(le_div_iff₀ hn).mp hl]

private theorem Hpos (p : Large q A) (h : Pair q A α β θ l n) (w : Higher q A θ B) :
    0 < H q θ B := by
  have hb := w.B0
  have hθ := h.t0
  have hk := p.kpos
  have hq := p.q0
  unfold H c₁
  positivity


private theorem left_lower (p : Large q A) (h : Pair q A α β θ l n) (w : Higher q A θ B)
    (hu : R q A α β θ ≤ B) : lo q θ B ≤ l := by
  have ha := p.Apos
  have hk := p.kpos
  have hq := p.q0
  have hl := h.l0
  have hq' : 0 < 1+q := by linarith
  have hc : 0 < c₁ θ B := div_pos (mul_pos (by norm_num) w.B0) h.t0
  have he : n^(k q) ≤ (c₁ θ B)^(k q)*A := by
    have hh := Real.rpow_le_rpow (ha.trans h.An).le (mfar p h w hu) hk.le
    rwa [Real.mul_rpow hc.le (Upos ha).le,p.powU ha] at hh
  have hi : A^(k q) ≤ A := by
    have hh := Real.rpow_le_rpow_of_exponent_le p.A1 (show k q ≤ 1 by unfold k; linarith)
    simpa using hh
  have hs : l^(-1-q) ≤ H q θ B := by
    apply le_of_mul_le_mul_left _ (div_pos ha hq')
    calc
      _ ≤ V q A l := by
        unfold V
        have hx := sub_nonneg.mpr p.A1
        exact le_add_of_nonneg_left (by positivity)
      _ = V q A n := h.height
      _ ≤ n^(k q)/(k q)+(1/q+1)*A^(k q) := height_max p h
      _ ≤ ((c₁ θ B)^(k q)*A)/(k q)+(1/q+1)*A := by gcongr
      _ = _ := by unfold H; field_simp; ring
  unfold lo
  have ht := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hl _) hs
    (show -((1+q)⁻¹) ≤ 0 from neg_nonpos.mpr (inv_nonneg.mpr hq'.le))
  rwa [← Real.rpow_mul hl.le,show (-1-q)*(-((1+q)⁻¹))=1 by field_simp; ring,
    Real.rpow_one] at ht


theorem nonpos (p : Large q A) (h : Pair q A α β θ l n) (w : Higher q A θ B)
    (hu : R q A α β θ ≤ B) : gap q l n ≤ 0 := by
  have hn := p.Apos.trans h.An
  have hl := h.l0
  have hm := p.mpos
  have hc := p.cpos
  have hA := Upos (q := q) p.Apos
  have hk := p.kpos
  have hq := p.q0
  have hL : 0 < lo q θ B := Real.rpow_pos_of_pos (Hpos p h w) _
  have hN : 0 < n^(k q) := by positivity
  have hd : 0 ≤ n^(k q)-l^(k q) := by linarith [(denominator p h).1]
  unfold gap
  apply div_nonpos_of_nonpos_of_nonneg _ hd
  apply sub_nonpos.mpr
  have hy : 1+m q ≤ n^q*(lo q θ B)^(k q) := by
    have hlar := Real.rpow_le_rpow (mul_pos hc hA).le (far p h).2.1 hq.le
    rw [Real.mul_rpow hc.le hA.le,p.Upow] at hlar
    have hz := w.hs
    rw [Real.rpow_neg hc.le,Real.rpow_neg hL.le,← div_eq_mul_inv,← div_eq_mul_inv,
      div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at hz
    nlinarith only [hz,mul_le_mul_of_nonneg_right hlar (show 0 ≤ (lo q θ B)^(k q) by positivity)]
  unfold J
  calc
    _ ≤ n^(k q)/n := by gcongr; linarith
    _ = 1/n^q := by rw [powquot hn]; field_simp
    _ ≤ (lo q θ B)^(k q)/(1+m q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hy]
    _ ≤ _ := by
      have hx := Real.rpow_le_rpow hL.le (left_lower p h w hu) hk.le
      exact div_le_div₀ (by positivity) hx (by positivity) (by linarith [h.lm])

theorem fraction (p : Large q A) (h : Pair q A α β θ l n) (w : Higher q A θ B)
    (hu : R q A α β θ ≤ B) :
    θ/C q ≤ α/U q A ∧ θ/(C q*B) ≤ α/(α+β) := by
  have hv := nonpos p h w hu
  have hA := Upos (q := q) p.Apos
  have hT := (estimates p h).2
  have hb := w.B0
  have hc := p.Cpos
  have hsum := add_pos h.a0 h.b0
  have h₁ : θ/C q ≤ α/U q A := by
    rw [div_le_iff₀ hc,div_mul_eq_mul_div,mul_div_assoc,divided p h]
    linarith only [mul_nonpos_of_nonneg_of_nonpos h.b0.le hv,
      mul_le_mul_of_nonneg_left (hT.1.trans hT.2) h.a0.le]
  have h₂ := (div_le_iff₀ hA).mp ((restriction p h).trans hu)
  refine ⟨h₁,(div_le_div_iff₀ (mul_pos hc hb) hsum).mpr ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left h₂ h.t0.le,
    mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hc hA).mp h₁) hb.le]


open FourCycles

/-- The ordinate bound and both barrier estimates from a single
    physical return. No statement about derivatives of coefficients
    along a parameter path enters the hypotheses. -/
theorem physical {p : Params} (hh : Large p.q p.A) (ht : 0 < p.θ)
    (ha : 0 < p.α) (hb : 0 < p.β) {Γ : Orbit} {P : ℝ → ℝ} {s : ℝ}
    (hP : ReturnAt p.field Γ P s) (hu : Γ ⊆ upperHalfPlane)
    (hn : deriv P s ≤ 1) :
    (∃ z ∈ Γ, 4*p.A/Real.sqrt p.q ≤ z.2) ∧
    p.θ/C p.q ≤ R p.q p.A p.α p.β p.θ ∧
    ∀ B, Higher p.q p.A p.θ B → R p.q p.A p.α p.β p.θ ≤ B →
      p.θ/(C p.q*B) ≤ p.α/(p.α+p.β) := by
  obtain ⟨l,n,hl,hl',hAn,⟨z,hz,hz'⟩,hV,hF⟩ :=
    ChamberCritical.critical_pair hh.q0 (by linarith only [hh.q1]) hh.mlt ht ha hb hu hP hn
  have hx : Pair p.q p.A p.α p.β p.θ l n := ⟨ha,hb,ht,hl,hl',hAn,hV,hF⟩
  obtain ⟨hpre,hlo,_,_⟩ := far hh hx
  refine ⟨⟨z,hz,(hpre.trans hlo).trans hz'⟩,(lower hh hx).1.trans (lower hh hx).2,?_⟩
  exact fun _ hB hr => (fraction hh hx hB hr).2

theorem marked {p : Params} (hh : Large p.q p.A) (ht : 0 < p.θ)
    (ha : 0 < p.α) (hb : 0 < p.β) {Γ : Orbit} {z : Plane} {P : ℝ → ℝ} {s : ℝ}
    (hP : ReturnAt p.field Γ P s) (hs : Surrounds Γ z) (hz : 0 < z.2)
    (hzero : p.field.eval z = 0) (hn : deriv P s ≤ 1) :
    (∃ v ∈ Γ, 4*p.A/Real.sqrt p.q ≤ v.2) ∧
    p.θ/C p.q ≤ R p.q p.A p.α p.β p.θ ∧
    ∀ B, Higher p.q p.A p.θ B → R p.q p.A p.α p.β p.θ ≤ B →
      p.θ/(C p.q*B) ≤ p.α/(p.α+p.β) :=
  physical hh ht ha hb hP (Confinement.upper_orbit hP.periodic hs hzero hz) hn


open Filter

theorem eventually_large (hq : 0 < q) (hu : q < 1/3) (hB : 0 < B) (θ : ℝ) :
    ∃ Astar : ℝ, ∀ A ≥ Astar, Large q A ∧ Higher q A θ B := by
  have hk : 0 < k q := by unfold k; linarith
  have hz : 0 < 2-(k q)⁻¹ := by
    rw [sub_pos, ← one_div,div_lt_iff₀ hk]
    unfold k; linarith
  have hs := tendsto_rpow_atTop (div_pos hq hk)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (8:ℝ),eventually_ge_atTop (2*m q),
    (tendsto_rpow_atTop hq).eventually (eventually_ge_atTop (4*(1+q)*(m q)^q)),
    hs.eventually (eventually_ge_atTop (4/(c q*Real.sqrt q))),
    (tendsto_rpow_atTop hz).eventually (eventually_ge_atTop (32*B/θ)),
    hs.eventually (eventually_ge_atTop ((1+m q)*(c q)^(-q)*(lo q θ B)^(-(k q))))] with
    x hx h1 h2 h3 h4 h5
  exact ⟨⟨hq,hu,hx,h1,h2,h3⟩,⟨hB,h4,h5⟩⟩

/-- A sequence of nonrepelling returns obeying the power barrier
    cannot escape to infinite damping ratio. -/
theorem compact_bound {p : Params} (hh : Large p.q p.A) (ht : 0 < p.θ)
    (ha : 0 < p.α) (hb : 0 < p.β) {Γ : Orbit} {P : ℝ → ℝ} {s : ℝ}
    (hP : ReturnAt p.field Γ P s) (hu : Γ ⊆ upperHalfPlane)
    (hn : deriv P s ≤ 1) {Astar τ : ℝ} (hstar : 0 < Astar) (hτ : 0 < τ)
    (hbound : (p.A/Astar)^τ*R p.q p.A p.α p.β p.θ ≤ B) :
    p.A ≤ Astar*(C p.q*B/p.θ)^(τ⁻¹) := by
  have h := (physical hh ht ha hb hP hu hn).2.1
  have hc := hh.Cpos
  have hz := div_pos hh.Apos hstar
  have hpos := Real.rpow_pos_of_pos hz τ
  have hf : (p.A/Astar)^τ ≤ C p.q*B/p.θ := by
    have he := (mul_le_mul_of_nonneg_left h hpos.le).trans hbound
    rw [← mul_div_assoc,div_le_iff₀ hc] at he
    exact (le_div_iff₀ ht).mpr (by linarith only [he])
  have he := Real.rpow_le_rpow hpos.le hf (inv_nonneg.mpr hτ.le)
  rw [Real.rpow_rpow_inv hz.le hτ.ne',div_le_iff₀ hstar] at he
  linarith only [he]


open ChamberLoopBarrier (dA dminus)

def eta (q A α β t : ℝ) := α*dA q A/(α*dA q A+t*β*dminus q A)
def time (q θ B : ℝ) := q*θ/(2*k q*C q*B)
def step (q A : ℝ) := X q A/(1+A)
def num (q A K θ : ℝ) := K+(A-1)*k q*θ/q
def loss (q A u : ℝ) := u*(1+A)/(k q*A*dA q A)
def drive (q A K θ u : ℝ) :=
  K/(1+A)+k q*θ-num q A K θ*loss q A u

private theorem coeff (p : Large q A) :
    0 < dminus q A ∧ dminus q A ≤ dA q A ∧ dA q A < A/(q*k q) := by
  have hk : 0 < 1-q := p.kpos
  have hA := p.Apos
  have hq := p.q0
  have ht := p.Xpos
  unfold X k at ht
  have hp : 0 < q*(1-q) := by positivity
  have hu : 0 < q*(1+q) := by positivity
  unfold dminus dA k
  refine ⟨?_,?_,?_⟩
  · rw [sub_pos,div_lt_div_iff₀ hp hu]
    nlinarith only [mul_pos hq ht]
  · gcongr <;> linarith
  exact sub_lt_self _ (by positivity)

private theorem gain (p : Large q A) (ha : 0 < α) (hb : 0 < β) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 2) : α/(2*(α+β)) ≤ eta q A α β t := by
  obtain ⟨hm,hD,_⟩ := coeff p
  have hd := hm.trans_le hD
  have hhh : α*dA q A+t*β*dminus q A ≤ 2*(α+β)*dA q A := by
    have h : t*β*dminus q A ≤ 2*β*dA q A := by gcongr
    linarith only [h,mul_pos ha hd]
  unfold eta
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hhh ha.le]

/-- On the constrained motion the derivative of the power barrier
    at the base point. K below denotes the sum of the two residues. -/
theorem rate {a K : ℝ → ℝ} {x u τ : ℝ} (p : Large q (a x))
    (hA : HasDerivAt a (step q (a x)) x)
    (hK : HasDerivAt K (drive q (a x) (K x) θ u) x) :
    HasDerivAt (fun y => a y^τ*R q (a y) (K y) 0 θ)
      (a x^τ*R q (a x) (K x) 0 θ*(τ*step q (a x)/(a x)-loss q (a x) u)) x := by
  have hq := p.q0
  have hk := p.kpos
  have ha := p.Apos
  have hx := p.Xpos
  have hden := Upos (q := q) hx
  have hm : HasDerivAt (fun y => num q (a y) (K y) θ)
     (num q (a x) (K x) θ/(1+a x)-num q (a x) (K x) θ*loss q (a x) u) x := by
    have h := hK.add ((((hA.sub_const 1).mul_const (k q)).mul_const θ).div_const q)
    have he : drive q (a x) (K x) θ u + step q (a x)*k q*θ/q =
        num q (a x) (K x) θ/(1+a x)-num q (a x) (K x) θ*loss q (a x) u := by
      unfold drive step X num k; field_simp; ring
    rw [he] at h
    exact h
  have hd : HasDerivAt (fun y => U q (X q (a y))) (U q (X q (a x))/(1+a x)) x := by
    have hX : HasDerivAt (fun y => X q (a y)) (k q * step q (a x)) x :=
      ((hA.const_mul (k q)).sub_const 1).sub_const q
    have h := hX.rpow_const (p := (k q)⁻¹) (Or.inl hx.ne')
    have he : k q*step q (a x)*(k q)⁻¹*(X q (a x))^((k q)⁻¹-1) = U q (X q (a x))/(1+a x) := by
      rw [Real.rpow_sub_one hx.ne']; unfold step U; field_simp
    rw [he] at h
    exact h
  have hh := (hA.rpow_const (p := τ) (Or.inl ha.ne')).mul (hm.div hd hden.ne')
  have he (y : ℝ) : R q (a y) (K y) 0 θ = num q (a y) (K y) θ/U q (X q (a y)) := by
    simp [num,R]
  simp_rw [he]
  have heq : (step q (a x)*τ*a x^(τ-1))*(num q (a x) (K x) θ/U q (X q (a x)))+
      a x^τ*((num q (a x) (K x) θ/(1+a x)-num q (a x) (K x) θ*loss q (a x) u)*U q (X q (a x))
         -num q (a x) (K x) θ*(U q (X q (a x))/(1+a x)))/(U q (X q (a x)))^2 =
      a x^τ*(num q (a x) (K x) θ/U q (X q (a x)))*(τ*step q (a x)/a x-loss q (a x) u) := by
    rw [Real.rpow_sub_one ha.ne']
    field_simp
    ring
  rw [← heq,mul_div_assoc]
  exact hh


private theorem reduces (p : Large q A) (hb : 0 < B) (hθ : 0 < θ) {u τ : ℝ}
    (hu : θ/(2*C q*B) ≤ u) (hτ : τ ≤ time q θ B) :
    τ*step q A/A-loss q A u < 0 := by
  have ha := p.Apos
  have hg := p.q0
  have hx := p.Xpos
  have hc := p.Cpos
  have hk := p.kpos
  have hw : 0 < step q A := div_pos hx (by linarith)
  have hw' : step q A < k q := by
    unfold step X
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu
  have ht : 0 < time q θ B := by unfold time; positivity
  obtain ⟨hm,hd,hD⟩ := coeff p
  have hD' := hm.trans_le hd
  have hc' : q < (1+A)/(k q*dA q A) := by
    rw [lt_div_iff₀ (mul_pos hk hD')]
    nlinarith only [(lt_div_iff₀ (mul_pos hg hk)).mp hD]
  have h : τ*step q A < u*((1+A)/(k q*dA q A)) := calc
    _ ≤ time q θ B*step q A := mul_le_mul_of_nonneg_right hτ hw.le
    _ < time q θ B*k q := mul_lt_mul_of_pos_left hw' ht
    _ = θ/(2*C q*B)*q := by unfold time; field_simp
    _ ≤ u*q := mul_le_mul_of_nonneg_right hu hg.le
    _ < _ := mul_lt_mul_of_pos_left hc' hu'
  rw [sub_neg,div_lt_iff₀ ha]
  calc
    _ < _ := h
    _ = _ := by unfold loss; field_simp

/-- The common speed exponent suffices at a single nonrepelling
    return under the actual coefficient bound and indicated velocity.
    This statement concerns the derivative only, not the construction
    of the continuation. -/
theorem decreases {p : Params} (hh : Large p.q p.A) (ht : 0 < p.θ)
    (ha : 0 < p.α) (hb : 0 < p.β) {Γ : Orbit} {P : ℝ → ℝ} {s : ℝ}
    (hP : ReturnAt p.field Γ P s) (hu : Γ ⊆ upperHalfPlane) (hn : deriv P s ≤ 1)
    (hB : Higher p.q p.A p.θ B) (hcap : R p.q p.A p.α p.β p.θ ≤ B)
    {t τ : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) (hτ : τ ≤ time p.q p.θ B)
    {a K : ℝ → ℝ} {x : ℝ} (hax : a x=p.A) (hkx : K x=p.α+p.β)
    (hA : HasDerivAt a (step p.q p.A) x)
    (hK : HasDerivAt K (drive p.q p.A (p.α+p.β) p.θ (eta p.q p.A p.α p.β t)) x) :
    deriv (fun y => a y^τ*R p.q (a y) (K y) 0 p.θ) x < 0 := by
  obtain ⟨_,hr,he⟩ := physical hh ht ha hb hP hu hn
  have hsmall : p.θ/(2*C p.q*B) ≤ eta p.q p.A p.α p.β t := by
    calc
      _ = (p.θ/(C p.q*B))/2 := by ring
      _ ≤ (p.α/(p.α+p.β))/2 := div_le_div_of_nonneg_right (he B hB hcap) (by norm_num)
      _ = p.α/(2*(p.α+p.β)) := by field_simp
      _ ≤ _ := gain hh ha hb h0 h2
  have hv := reduces hh hB.B0 ht hsmall hτ
  have hha : Large p.q (a x) := by rwa [hax]
  have hk' : HasDerivAt K
      (drive p.q (a x) (K x) p.θ (eta p.q p.A p.α p.β t)) x := by rwa [hax,hkx]
  have hD := rate (τ := τ) hha (hax.symm ▸ hA) hk'
  rw [hD.deriv,hax,hkx]
  have hr' : 0 < R p.q p.A (p.α+p.β) 0 p.θ := by
    simpa only [R,add_zero] using (div_pos ht hh.Cpos).trans_le hr
  exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hh.Apos _) hr') hv

end ChamberCoercive

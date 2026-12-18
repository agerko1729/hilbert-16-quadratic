/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberCollision.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefHigh261
import FourCycles.LimitEquilibrium

/-!
A nonrepelling physical orbit enclosing an upper sink imposes
a lower bound for any double opposite nullcline root. The scalar
input needs just the interior slope. The proof constructs a
decreasing weighted primitive on every surrounding periodic
orbit. It uses no neutral pressure or global continuation.
-/

noncomputable section
namespace ChamberCollision

def t (q : ℝ) : ℝ := 1 / (1+2*q)
def P (v y : ℝ) : ℝ := (y+v)^2 / (y*(1+y))
def d (q A y : ℝ) : ℝ := y/(1-q) + (A-1)/q + A/((1+q)*y)
def δ (q y : ℝ) : ℝ := (1+2*q)/(1+y) - 1/(1+y)^2

/-- The simple positive roots are m,u and the double root is -v.
The final four equations are from the factorization of y² R(y). -/
structure Wall (q C θ α β m A u v : ℝ) : Prop where
  qpos : 0 < q
  qlt : q < 1/3
  Cpos : 0 < C
  correction : C < θ
  gate : (1+A)*(125*(1-q)/32)*θ < β
  mpos : 0 < m
  mlt : m < A
  Alt : A < u
  vpos : 0 < v
  vlt : v < 1
  adjust : (1-q)*θ = (1-q)*C + q*(1+q)*(t q)^2
  constant : C*v^2*m*u = q*A^2*(t q)^2
  reciprocal : 2*q*t q / v = 1-1/A + q*t q*(1/m+1/u)
  atA : (1+A)*α = C*(1+v/A)^2*(A-m)*(u-A)
  atNeg : (1+A)*β = C*(1-v)^2*(1+m)*(1+u)

/-- Logarithmic position derivative of the interior force at the critical pair. -/
def rate (q m A u v l : ℝ) : ℝ :=
  2/(l+v) - (1+q)/l - 1/(1+l) - (A-m)/((A-l)*(m-l)) - 1/(u-l)

/-- Only a lower bound on minus the interior slope divided by C
is needed from the matching of the two flights. -/
structure Critical (q m A u v l : ℝ) : Prop where
  lpos : 0 < l
  llt : l < m
  slope : 1-q ≤ l^2 * P v l * (m-l) * (u-l) / ((A-l)^2*(1+l)) * rate q m A u v l

variable {q C θ α β m A u v l : ℝ}

private theorem P_pos (hv : 0 < v) (hl : 0 < l) : 0 < P v l := by
  unfold P
  positivity

/-- Numerical consequences of the hypothetical opposite bound. -/
private theorem root_est (hw : Wall q C θ α β m A u v) (hc : Critical q m A u v l)
    (hv₂ : v ≤ 2*q*t q) :
    (1+q)*m < q*A ∧ v < l ∧ 2*l < m ∧ 8*v < m ∧
    15*q*t q/8 < v ∧ q < 1/6 ∧ v < 1/4 ∧ 13 < A := by
  have hq := hw.qpos
  have hv := hw.vpos
  have hm := hw.mpos
  have hl := hc.lpos
  have hA := hm.trans hw.mlt
  have hu := hA.trans hw.Alt
  have hk : 0 < 1-q := by linarith only [hw.qlt]
  have hAm := sub_pos.mpr hw.mlt
  have hml := sub_pos.mpr hc.llt
  have hAl := sub_pos.mpr (hc.llt.trans hw.mlt)
  have hul := sub_pos.mpr (hc.llt.trans (hw.mlt.trans hw.Alt))
  have ht : 0 < t q := by unfold t; positivity
  have ht₁ : q*t q < 1 := by unfold t; field_simp; linarith
  have recip := hw.reciprocal
  have hrec : 1/A ≤ q*t q*(1/m+1/u) := by
    have := (le_div_iff₀ hv).mpr (show 1*v ≤ 2*q*t q by linarith)
    linarith
  have hma : (1+q)*m < q*A := by
    have h : 1/A < q*t q*(1/m+1/A) :=
      lt_of_le_of_lt hrec (by gcongr; exact hw.Alt)
    unfold t at h
    field_simp at h
    linarith only [h]
  have hrate : 0 < rate q m A u v l :=
    pos_of_mul_pos_right (lt_of_lt_of_le hk hc.slope)
      (by have hp := P_pos hv hl; positivity)
  unfold rate at hrate
  have hm1 : 1/((1+q)*(m-l)) < (A-m)/((A-l)*(m-l)) := by
    field_simp
    nlinarith only [hma, hl]
  have hml1 : 1/((1+q)*(m-l)) < 2/(l+v)-(1+q)/l := by
    have h₁ : 0 < 1/(1+l) := by positivity
    have h₂ : 0 < 1/(u-l) := by positivity
    linarith only [hrate,hm1,h₁,h₂]
  have hml2 : 1/(m-l) < 2/(l+v)-1/l := calc
    _ = (1+q)*(1/((1+q)*(m-l))) := by field_simp
    _ < (1+q)*(2/(l+v)-(1+q)/l) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_pos hq hv, mul_pos (sq_pos_of_pos hq) (add_pos hl hv)]
  field_simp at hml2
  have key : 2*l^2 < m*(l-v) := by linarith only [hml2]
  have hlv : v < l := sub_pos.mp <|
    pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) key) hm.le
  have hlm : 2*l < m := by
    by_contra! bad
    nlinarith only [key, mul_le_mul_of_nonneg_right bad hl.le, mul_pos hm hv]
  have hv8 : 8*v < m := by
    by_contra! bad
    nlinarith only [key, mul_le_mul_of_nonneg_right bad (sub_nonneg.mpr hlv.le),
      sq_nonneg (l-2*v)]
  have hv15 : 15*q*t q/8 < v := by
    have h : q*t q/u < 1/A := by gcongr; exact hw.Alt.le
    have h' : 2*q*t q/v < 1+q*t q/m := by
      simp only [div_eq_mul_inv] at h recip ⊢
      linarith only [h,recip]
    field_simp at h'
    by_contra! bad
    nlinarith only [h',mul_lt_mul_of_pos_right hv8 (mul_pos hq ht),
      mul_le_mul_of_nonneg_left bad hm.le]
  have hq6 : q < 1/6 := by
    by_contra! bad
    have hv₁ : 15/64 ≤ v := le_of_lt (lt_of_le_of_lt (by
      unfold t
      field_simp
      linarith only [bad]) hv15)
    have hi : 1/(1+l) < 2/(l+v)-(1+q)/l := by
      have h₁ : 0 < (A-m)/((A-l)*(m-l)) := by positivity
      have h₂ : 0 < 1/(u-l) := by positivity
      linarith only [hrate,h₁,h₂]
    have h : 1/(1+l) < 2/(l+15/64)-(1+1/6)/l := hi.trans_le (by gcongr)
    field_simp at h
    nlinarith only [h, sq_nonneg (l-1)]
  have hv4 : v < 1/4 := hv₂.trans_lt (by unfold t; field_simp; linarith only [hq6])
  have h13 : 13 < A := by
    have hm15 : 15*q*t q < m := by linarith only [hv15, hv8]
    have h₁ : 13 < 15*(1+q)*t q := by unfold t; field_simp; linarith only [hq6]
    apply lt_of_mul_lt_mul_left (a := q) _ hq.le
    nlinarith only [mul_lt_mul_of_pos_right hm15 (show 0<1+q by positivity),
      mul_lt_mul_of_pos_left h₁ hq, hma]
  exact ⟨hma,hlv,hlm,hv8,hv15,hq6,hv4,h13⟩

private theorem values (hw : Wall q C θ α β m A u v) :
    0 < α ∧ 0 < β ∧
    β/α = ((1-v)/(1+v/A))^2 * ((1+m)/(A-m)) * ((1+u)/(u-A)) := by
  have hC := hw.Cpos
  have hm := hw.mpos
  have hv := hw.vpos
  have hv₁ := sub_pos.mpr hw.vlt
  have hA := hm.trans hw.mlt
  have hu := hA.trans hw.Alt
  have hAm := sub_pos.mpr hw.mlt
  have huA := sub_pos.mpr hw.Alt
  have ha : 0 < α := pos_of_mul_pos_right (by rw [hw.atA]; positivity)
    (show 0 ≤ 1+A by positivity)
  have hb : 0 < β := pos_of_mul_pos_right (by rw [hw.atNeg]; positivity)
    (show 0 ≤ 1+A by positivity)
  refine ⟨ha, hb, ?_⟩
  rw [show β/α = ((1+A)*β)/((1+A)*α) by field_simp,hw.atA,hw.atNeg]
  field_simp

/-- The interior slope alone controls A/u for a short well. -/
private theorem small_well (hw : Wall q C θ α β m A u v) (hc : Critical q m A u v l)
    (hm₁ : m ≤ 1) (hv₂ : v ≤ 2*q*t q) (h9 : 9*A < u) :
    (1-q)*(A-1)*θ < q*α/2 := by
  obtain ⟨hma,hvl,_,_,_,hq6,hv4,h13⟩ := root_est hw hc hv₂
  have hq := hw.qpos
  have hm := hw.mpos
  have hv := hw.vpos
  have hl := hc.lpos
  have hC := hw.Cpos
  have hθ := hC.trans hw.correction
  have hA := hm.trans hw.mlt
  have hu := hA.trans hw.Alt
  have hk : 0 < 1-q := by linarith only [hq6]
  have hAm := sub_pos.mpr hw.mlt
  have hml := sub_pos.mpr hc.llt
  have hAl := sub_pos.mpr (hc.llt.trans hw.mlt)
  have hul := sub_pos.mpr (hc.llt.trans (hw.mlt.trans hw.Alt))
  have hP : P v l ≤ 1+l := by
    unfold P
    field_simp
    nlinarith only [mul_pos hl (sub_pos.mpr hvl),mul_pos hv (sub_pos.mpr hvl),
      mul_nonneg hl.le (sq_nonneg (l-1))]
  have hr : rate q m A u v l < 1/l := by
    have h₁ : 2/(l+v) - (1+q)/l < 1/l := by
      field_simp
      nlinarith only [hv,mul_pos hq (add_pos hl hv)]
    have h₂ : 0 < 1/(1+l) + (A-m)/((A-l)*(m-l)) + 1/(u-l) := by positivity
    unfold rate
    linarith only [h₁,h₂]
  have hPP := P_pos hv hl
  have hslope : 1-q < l*(m-l)*u/(A-l)^2 := calc
    _ ≤ _ := hc.slope
    _ < l^2 * P v l * (m-l) * (u-l) / ((A-l)^2*(1+l)) * (1/l) := by gcongr
    _ ≤ l^2 * (1+l) * (m-l) * u / ((A-l)^2*(1+l)) * (1/l) := by
      gcongr; linarith only [hl]
    _ = _ := by field_simp
  have hkm : (1-q)*A < 3/10*q*u := by
    have h₁ : 12/13*A < A-l := by linarith only [h13,hm₁,hc.llt]
    have h₂ : l*(m-l) < q*A/4 := by
      nlinarith only [sq_nonneg (m-2*l),mul_le_mul_of_nonneg_right hm₁ hm.le,hma,mul_pos hm hq]
    have h₃ : (1-q)*(12/13*A)^2 < q*A/4*u := calc
      _ ≤ (1-q)*(A-l)^2 := by gcongr
      _ < l*(m-l)*u := (lt_div_iff₀ (sq_pos_of_pos hAl)).mp hslope
      _ < _ := by gcongr
    apply lt_of_mul_lt_mul_left (a:=A) _ hA.le
    linarith only [h₃,mul_pos (mul_pos hq hA) hu]
  have h₁ : (1-q)*A^2*θ = C*((1-q)*A^2 + (1+q)*v^2*m*u) := by
    linear_combination A^2 * hw.adjust - (1+q) * hw.constant
  have h₂ : (1+q)*v^2*m*u < 1/16*(q*A)*u := calc
    _ = v^2*((1+q)*m)*u := by ring
    _ < (1/4)^2*(q*A)*u := by gcongr
    _ = _ := by ring
  have h₃ : (1-q)*A^2*θ < C*((3/10+1/16)*q*A*u) := by
    rw [h₁]
    apply mul_lt_mul_of_pos_left _ hC
    linarith only [mul_lt_mul_of_pos_left hkm hA,h₂]
  have h₄ : C*(6/7*A)*(8/9*u) < (1+A)*α := by
    rw [hw.atA]
    have h₅ : 6/7*A < A-m := by linarith only [h13,hm₁]
    have h₆ : 8/9*u < u-A := by linarith only [h9]
    have h₇ : 1 < (1+v/A)^2 := by nlinarith only [div_pos hv hA]
    calc
      _ = C*1*(6/7*A)*(8/9*u) := by ring
      _ < _ := by gcongr
  apply lt_of_mul_lt_mul_left (a:=1+A) _ (by positivity)
  linarith only [h₃,mul_lt_mul_of_pos_left h₄ hq,mul_pos hk hθ,
    mul_pos hC (mul_pos hq (mul_pos hA hu))]

private theorem ratios (hw : Wall q C θ α β m A u v) (hc : Critical q m A u v l)
    (hv₂ : v ≤ 2*q*t q) :
    1/(2*A) < β/α ∧
      ((β/α < 1/5 ∧ (1-q)*(A-1)*θ < q*α/2) ∨ β/α < 8/3*q*(1-v)^2) := by
  obtain ⟨hma,_,_,_,_,hq6,hv4,h13⟩ := root_est hw hc hv₂
  have hq := hw.qpos
  have hm := hw.mpos
  have hv := hw.vpos
  have hv₁ := sub_pos.mpr hw.vlt
  have hA := hm.trans hw.mlt
  have hu := hA.trans hw.Alt
  have hAm := sub_pos.mpr hw.mlt
  have huA := sub_pos.mpr hw.Alt
  obtain ⟨ha,hb,id⟩ := values hw
  have h6 : 7*m < A := by
    nlinarith only [hma, mul_lt_mul_of_pos_right hq6 hAm]
  have h9 : 9*A < u := by
    have h₁ : (1+A)*(125*(1-q)/32)*(1+A) < (1-v)^2*(1+m)*(1+u) := by
      apply lt_of_mul_lt_mul_left (a := C) _ hw.Cpos.le
      rw [← mul_assoc C, ← mul_assoc C]
      have hθ : (1+A)*(125*(1-q)/32)*C < β :=
        lt_trans (mul_lt_mul_of_pos_left hw.correction
          (by have hh : 0 < 1-q := by linarith only [hq6]
              positivity)) hw.gate
      linarith only [mul_lt_mul_of_pos_left hθ (show 0<1+A by positivity),hw.atNeg]
    have h₂ : (1-v)^2*(1+m) ≤ (1+A)/3 := by
      have hh : (1-v)^2 ≤ 1 := by nlinarith only [hv,hw.vlt]
      nlinarith only [mul_le_mul_of_nonneg_right hh (show 0≤1+m by positivity),h6,h13]
    have h₃ : (1+A)*3*(1+A) < (1+A)*(125*(1-q)/32)*(1+A) := by
      gcongr
      linarith only [hq6]
    have hh : 3*(1+A) < (1+u)/3 := by
      apply lt_of_mul_lt_mul_left (a := 1+A) _ (by positivity)
      linarith only [h₃, h₁, mul_le_mul_of_nonneg_right h₂ (show 0≤1+u by positivity)]
    linarith only [hh]
  have first : 1/2 < ((1-v)/(1+v/A))^2 := by
    have hh : (18:ℝ)/25 ≤ (1-v)/(1+v/A) := by
      have hx : v/A ≤ 1/52 := (div_le_iff₀ hA).mpr (by linarith only [hv4,h13])
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hx,hv4]
    nlinarith only [hh]
  rw [id]
  constructor
  · calc
      _ = (1/2)*(1/A)*1 := by ring
      _ < _ := by
        have h₂ : 1/A < (1+m)/(A-m) := by
          field_simp
          nlinarith only [hm,mul_pos hm hA]
        have h₃ : 1 < (1+u)/(u-A) := (lt_div_iff₀ huA).mpr (by linarith)
        gcongr
  · have hx : (1-v)/(1+v/A) < 1-v := by
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith only [mul_pos hv₁ (div_pos hv hA)]
    have hz : (1+u)/(u-A) < 8/7 := (div_lt_iff₀ huA).mpr (by linarith only [h9,h13])
    rcases le_or_gt m 1 with low | high
    · refine Or.inl ⟨?_,small_well hw hc low hv₂ h9⟩
      have hx' : (1-v)/(1+v/A) < 1 := by linarith only [hx,hv]
      have hy : (1+m)/(A-m) < 1/6 := (div_lt_iff₀ hAm).mpr (by linarith only [low,h13])
      calc
        _ < (1:ℝ)^2 * (1/6) * (8/7) := by gcongr
        _ < _ := by norm_num
    right
    have hy : (1+m)/(A-m) < 7/3*q := (div_lt_iff₀ hAm).mpr (by
      linarith only [hma,high])
    calc
      _ < (1-v)^2 * (7/3*q) * (8/7) := by gcongr
      _ = _ := by ring

private def Λ (q A v : ℝ) : ℝ := (1-q)*d q A A*(v/(A+v))/t q

private theorem lower_Λ (hw : Wall q C θ α β m A u v) (hc : Critical q m A u v l)
    (hv₂ : v ≤ 2*q*t q) : 13/7 < Λ q A v := by
  obtain ⟨hma,_,_,h8,_,hq6,_,_⟩ := root_est hw hc hv₂
  have hq := hw.qpos
  have hm := hw.mpos
  have hv := hw.vpos
  have hk : 0 < 1-q := by linarith only [hq6]
  have hA := hm.trans hw.mlt
  have hu := hA.trans hw.Alt
  have ht : 0 < t q := by unfold t; positivity
  have h₁ : v/m < 1/8 := (div_lt_iff₀ hm).mpr (by linarith only [h8])
  have h₂ : v/u < 1/56 := (div_lt_iff₀ hu).mpr (by
    nlinarith only [h8, hma, hw.Alt, mul_lt_mul_of_pos_right hq6 (sub_pos.mpr hw.mlt)])
  have hv' : v < 2*q/(1+q) := hv₂.trans_lt (by
    unfold t
    field_simp
    linarith only [hq])
  calc
    _ < 2 - v/m - v/u := by linarith only [h₁,h₂]
    _ = v/(q*t q)*(1-1/A) := by
      have hr := hw.reciprocal
      field_simp at hr ⊢
      linarith only [hr]
    _ ≤ v/(q*t q) * ((A-(1-q)/(1+q))/(A+v)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp at hv' ⊢
      nlinarith only [mul_lt_mul_of_pos_left hv' hA, mul_pos hv (show 0<1+q by positivity)]
    _ = Λ q A v := by
      unfold Λ d
      field_simp
      ring

private def B₁ (q θ α β A : ℝ) := (A-1)/q * θ + (α+β)/(1-q)
private def C₁ (q θ α β A : ℝ) := 2*θ*A/(1+q) + 2*α/(1+q) - 2*β/(1-q)
private def B (q θ α β A v : ℝ) := (1-q)*B₁ q θ α β A/α - Λ q A v
private def D (q θ α β A v : ℝ) := (1-q)*C₁ q θ α β A/α - t q*Λ q A v
private def H (q α β A : ℝ) := (1-q)*(β/α)*d q A (-1)

private theorem bounds (hw : Wall q C θ α β m A u v) (hc : Critical q m A u v l)
    (hv₂ : v ≤ 2*q*t q) :
    B q θ α β A v < -(1/7) ∧ D q θ α β A v < 1/7 ∧ 1/7 < 2*q*H q α β A := by
  have hq := hw.qpos
  have hv := hw.vpos
  have hθ := hw.Cpos.trans hw.correction
  have hA := hw.mpos.trans hw.mlt
  obtain ⟨_,_,_,_,hv15,hq6,_,h13⟩ := root_est hw hc hv₂
  have hk : 0 < 1-q := by linarith only [hq6]
  have ht : 0 < t q := by unfold t; positivity
  obtain ⟨ha,hb,_⟩ := values hw
  obtain ⟨hlo,hhi⟩ := ratios hw hc hv₂
  have hΛ := lower_Λ hw hc hv₂
  have hbase : (1-q)*A*θ < 32/125*β := by
    linarith only [hw.gate,mul_pos hk hθ]
  have h₁ : (1-v)*(1+2*q) < 49/48 := by
    unfold t at hv15
    field_simp at hv15
    linarith only [hv15,hq6]
  constructor
  · rcases hhi with ⟨hhi,hθ'⟩ | hhi
    · have he : (1-q)*B₁ q θ α β A/α = 1+β/α+(1-q)*(A-1)*θ/(q*α) := by
        unfold B₁
        field_simp
        ring
      have hx : (1-q)*(A-1)*θ/(q*α) < 1/2 :=
        (div_lt_iff₀ (mul_pos hq ha)).mpr (by linarith only [hθ'])
      unfold B
      linarith only [he,hhi,hx,hΛ]
    have h₂ : q+32/125 ≤ 32/125*(1+2*q)^2 := by nlinarith only [hq]
    have hi : (1+32/(125*q))*(β/α) < 5/7 := calc
      _ < (1+32/(125*q))*(8/3*q*(1-v)^2) := by gcongr
      _ = 8/3*(q+32/125)*(1-v)^2 := by field_simp
      _ ≤ 8/3*(32/125*(1+2*q)^2)*(1-v)^2 := by gcongr
      _ = 8/3*(32/125)*((1-v)*(1+2*q))^2 := by ring
      _ < 8/3*(32/125)*(49/48)^2 := by
        have h : 0 < 1-v := sub_pos.mpr hw.vlt
        gcongr
      _ < _ := by norm_num
    have hb' : (1-q)*B₁ q θ α β A/α < 1+(1+32/(125*q))*(β/α) := by
      unfold B₁
      field_simp
      linarith only [hbase,mul_pos hk hθ]
    unfold B
    linarith only [hi,hb',hΛ]
  constructor
  · have ht' : t q ≤ 1 := by unfold t; field_simp; linarith only [hq]
    have ht₂ : (1-q)/(1+q) ≤ t q := by unfold t; field_simp; nlinarith only [sq_nonneg q]
    have hd' : (1-q)*C₁ q θ α β A/α < 2*((1-q)/(1+q)) := by
      unfold C₁
      field_simp
      linarith only [hbase,mul_pos hq hb,hb]
    unfold D
    linarith only [hd',ht₂,ht',mul_lt_mul_of_pos_left hΛ ht]
  · have h₃ : A/2 < q*(1-q)*d q A (-1) := by
      unfold d
      field_simp
      nlinarith only [hq6,h13,mul_lt_mul_of_pos_left hq6 hA]
    unfold H
    calc
      _ < 2*(1/(2*A))*(A/2) := by field_simp; linarith
      _ < 2*(β/α)*(q*(1-q)*d q A (-1)) := by gcongr
      _ = _ := by ring

/-- The uniform inequality on the whole positive half-axis. -/
private theorem affine_bound (hw : Wall q C θ α β m A u v) (hc : Critical q m A u v l)
    (hv₂ : v ≤ 2*q*t q) {y : ℝ} (hy : 0 < y) :
    B q θ α β A v*y + D q θ α β A v ≤ H q α β A * δ q y := by
  obtain ⟨hB,hD,hH⟩ := bounds hw hc hv₂
  obtain ⟨_,_,_,_,_,hq6,_,_⟩ := root_est hw hc hv₂
  have hq := hw.qpos
  have hH₀ : 0 < H q α β A :=
    pos_of_mul_pos_right (lt_trans (by norm_num) hH) (by positivity)
  by_cases hy' : y ≤ 1
  · have hδ : 2*q ≤ δ q y := by
      unfold δ
      field_simp
      have hh : 0 < 1-2*q*(1+y) := by
        nlinarith only [mul_le_mul_of_nonneg_left hy' hq.le,hq6]
      nlinarith only [mul_pos hy hh]
    linarith only [mul_lt_mul_of_pos_right hB hy, hy, hD, hH,
      mul_le_mul_of_nonneg_left hδ hH₀.le]
  · have hδ : 0 ≤ δ q y := by
      unfold δ
      field_simp
      nlinarith only [hq,hy,mul_pos hq hy]
    linarith only [mul_lt_mul_of_pos_right hB hy,not_le.mp hy',hD,mul_nonneg hH₀.le hδ]

open FourCycles FourCycles.Saddle Set Filter
open scoped Topology
variable {p : Params}

/-- The smooth correction cleared of its positive denominator dominates
kθ. The extra pole makes the upper bound still stricter. -/
theorem exterior_slope (hp : p.admissible)
    (hb : (1+p.A)*125*p.k*p.θ/32 < p.β) {n : ℝ} (hn : p.A < n) :
    Saddle.slope p n < -p.k*p.C := by
  have hq := hp.2.1.1
  have hk : 0 < p.k := sub_pos.mpr (by linarith only [hp.2.1.2.1])
  have ha := hp.2.2.1
  have hθ := hp.2.1.2.2.2
  have hβ := hθ.trans hp.2.2.2.1
  have hA := hp.1
  have hA₂ := p.A_gt hp
  have hn₂ := hA₂.trans hn
  have hn₀ := hA.trans hn
  have hAn := sub_pos.mpr hn
  have star : 4 < p.A+2*p.q*(1+p.A) := by
    have h := hp.2.2.2.2.1
    unfold Params.pStar Params.p Params.k at h
    field_simp at h
    linarith only [h]
  have cutoff : p.β*(p.k-p.q*p.A) < p.k*p.θ*(1+p.A)^2 := by
    have h := hp.2.2.2.2.2
    unfold Params.f Params.p at h
    field_simp at h
    unfold Params.k at h ⊢
    linarith only [h]
  have big : 3*p.k*p.θ < p.k*p.θ*(p.A-1)+p.β*p.q := by
    have h : 2*(1+p.A)*p.k*p.θ < p.β := by
      linarith only [hb, show 0 < (1+p.A)*p.k*p.θ by positivity]
    linarith only [mul_lt_mul_of_pos_left star (mul_pos hk hθ),
      mul_lt_mul_of_pos_right h hq]
  have hpoly : 0 < p.k*p.θ*((p.A-1)*n^2-3*n-1)+p.β*p.q*n^2 := by
    have h : 0 < 3*n^2-3*n-1 := by nlinarith only [hn₂]
    linarith only [mul_lt_mul_of_pos_right big (sq_pos_of_pos hn₀),
      mul_pos (mul_pos hk hθ) h]
  have hs : 0 < p.k*p.θ*(p.A+(p.A-1)*n)*(1+n)^2-p.β*(p.k-p.q*n)*n^2 := by
    linarith only [mul_pos hAn hpoly,
      mul_lt_mul_of_pos_right cutoff (sq_pos_of_pos hn₀)]
  have hS := S_pos p hn₀
  have he : -p.k*p.C - Saddle.slope p n =
        (p.k*p.θ*(p.A+(p.A-1)*n)*(1+n)^2-p.β*(p.k-p.q*n)*n^2) /
          ((n-p.A)*(1+n)^3) +
        p.α*n^2*(p.k*p.A+p.q*n) / ((n-p.A)^3*(1+n)) := by
    unfold Saddle.slope regularD Sd Jd poleD heightD
    rw [theta_eq]
    field_simp
    ring
  apply sub_pos.mp
  rw [he]
  positivity

/-- A restriction of FourCycles.Saddle.SinkRange.witness to the
overlap of the two flights, retaining strict positivity of W. -/
private theorem inside (hp : p.indefinite) (ha : p.admissible)
    (hb : (1+p.A)*125*p.k*p.θ/32 < p.β) (s : Flights p)
    (hs : s.e.duration ≤ s.i.duration) :
    ∃ l n, 0 < l ∧ l < p.A ∧ p.A < n ∧ height p l = height p n ∧
       W p n = W p l ∧ 0 < W p n ∧ Saddle.slope p l < -p.k*p.C := by
  have hr := p.saddleRange_of_positive hp.1 hp.2.2.1 hp.2.2.2
  have hq : p.q ≠ -1 := by linarith only [hp.2.2.1]
  by_contra! bad
  have cross : Excursion.Crossings s.e s.i := by
    refine ⟨fun t ht => (s.right_slope hr hq ht).differentiableAt,
      fun t ht => (s.left_slope hr hq ht).differentiableAt,?_⟩
    intro x hx he
    have hu : x ∈ Ioc 0 s.e.h := ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
    have hv : x ∈ Ioc 0 s.i.h := ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
    rw [(s.right_slope hr hq hu).deriv, (s.left_slope hr hq hv).deriv]
    obtain ⟨hl,hlA,h₁⟩ := s.left x hv
    obtain ⟨hAn,h₂⟩ := s.right x hu
    exact (exterior_slope ha hb hAn).trans_le
      (bad _ _ hl hlA hAn (h₁.trans h₂.symm) he (s.restoring ha.2.2.1 x hu))
  apply hs.not_gt
  apply cross.duration s.common
  intro x hx _ y hy
  have h : y ∈ Ioc 0 s.e.h := ⟨hx.1.trans hy.1,hy.2⟩
  rw [(s.right_slope hr hq h).deriv]
  have H := exterior_slope ha hb (s.right y h).1
  linarith only [H,mul_pos (k_pos p hp) hp.2.1]

/-- Factoring the quartic at two specified roots, without assuming
the existence or location of the other positive root. -/
private theorem factor {C e f g h m v : ℝ} (hC : C ≠ 0) (hmv : m+v ≠ 0)
    (z : C*m^4+e*m^3+f*m^2+g*m+h=0)
    (z₀ : C*v^4-e*v^3+f*v^2-g*v+h=0)
    (z₁ : -4*C*v^3+3*e*v^2-2*f*v+g=0) :
    ∃ u : ℝ, g = C*(2*v*m*u-v^2*(m+u)) ∧ h = C*v^2*m*u ∧
      ∀ y : ℝ, C*y^4+e*y^3+f*y^2+g*y+h=C*(y+v)^2*(y-m)*(y-u) := by
  let c := f-2*e*v+3*C*v^2
  have hd (y : ℝ) : C*y^4+e*y^3+f*y^2+g*y+h =
      (y+v)^2*(C*y^2+(e-2*C*v)*y+c) := by
    unfold c
    linear_combination z₀ + (y+v)*z₁
  rw [hd] at z
  have hz := (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ hmv)
  let u := 2*v-e/C-m
  have he : e = C*(2*v-m-u) := by dsimp [u]; field_simp; ring
  rw [he] at hz
  have hce : c = C*m*u := by linarith only [hz]
  have hp (y : ℝ) : C*y^4+e*y^3+f*y^2+g*y+h=C*(y+v)^2*(y-m)*(y-u) := by
    rw [hd,hce,he]
    ring
  refine ⟨u,?_,by linarith only [hp 0],hp⟩
  linarith only [hp 1,hp (-1),he]

/-- The complete rational nullcline on nonzero ordinates. -/
def Roots (p : Params) (m u v : ℝ) : Prop :=
  ∀ y, y ≠ 0 → p.R y = p.C*(y+v)^2*(y-m)*(y-u)/y^2

private theorem wall {m v : ℝ} (hp : p.indefinite) (ha : p.admissible)
    (hb : (1+p.A)*125*p.k*p.θ/32 < p.β) (hm : 0 < m) (hmA : m < p.A)
    (hRm : p.R m = 0) (hv : 0 < v) (hRv : p.R (-v) = 0) (hd : deriv p.R (-v) = 0) :
    ∃ u, Wall p.q p.C p.θ p.α p.β m p.A u v ∧ Roots p m u v := by
  have hq := hp.2.2.1
  have hA := hp.1
  have hA₂ := p.A_gt ha
  have ht := t_pos p hp
  have hC := hp.2.1
  have hα := ha.2.2.1
  have hβ := ha.2.1.2.2.2.trans ha.2.2.2.1
  have hnv := neg_ne_zero.mpr hv.ne'
  let f := p.j-p.A*p.t
  let g := Confinement.c₁ p
  let h := Confinement.c₂ p
  have hh : 0 < h := by unfold h Confinement.c₂; positivity
  have full (y : ℝ) (hy : y ≠ 0) :
      y^2*p.R y=p.C*y^4+p.e*y^3+f*y^2+g*y+h := by
    rw [p.R_expand hy]
    unfold f g h Confinement.c₁ Confinement.c₂
    field_simp
    ring
  have z := full m hm.ne'
  have z₀ := full (-v) hnv
  rw [hRm,mul_zero] at z
  rw [hRv,mul_zero] at z₀
  rw [(Confinement.slope_deriv p hnv).deriv] at hd
  change 2*p.C*(-v)+p.e - g/(-v)^2 - 2*h/(-v)^3=0 at hd
  have hs : 2*p.C*v^4-p.e*v^3+g*v-2*h=0 := by
    field_simp at hd
    linarith only [hd]
  have z₁ : -4*p.C*v^3+3*p.e*v^2-2*f*v+g=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hv.ne'
    linear_combination 2*z₀ - hs
  obtain ⟨u,ug,uh,uf⟩ := factor hC.ne' (add_pos hm hv).ne' z.symm
    (by linarith only [z₀]) z₁
  have hroot : Roots p m u v := by
    intro y hy
    apply (eq_div_iff (pow_ne_zero _ hy)).mpr
    rw [mul_comm,full y hy,uf]
  have hAt : (1+p.A)*p.α=p.C*(1+v/p.A)^2*(p.A-m)*(u-p.A) := by
    unfold Params.α
    rw [hroot p.A hA.ne']
    field_simp
    ring
  have huA : p.A < u := by
    have H := hAt ▸ mul_pos (show 0<1+p.A by positivity) hα
    exact sub_pos.mp (pos_of_mul_pos_right H (by have := sub_pos.mpr hmA; positivity))
  have hu := hA.trans huA
  have hnm : (1+p.A)*p.β=p.C*(1-v)^2*(1+m)*(1+u) := by
    unfold Params.β
    rw [hroot (-1) (by norm_num)]
    field_simp
    ring
  have hv₁ : v < 1 := by
    by_contra! bad
    have he : p.e < 0 := by
      rw [p.interpolate_e hA (by positivity)]
      have hv' := mul_neg_of_pos_of_neg
        (show 0 < p.C + (1+p.q)*p.t^2 by positivity) (show 1-p.A < 0 by linarith)
      linarith only [hα,hβ,hv']
    have hg : 2*h < g := by
      unfold h g Confinement.c₁ Confinement.c₂ Params.t
      field_simp
      linarith only [hA₂,ha.2.1.2.1]
    linarith only [hs,show 0 < p.C*v^4 by positivity,hg,
      mul_le_mul_of_nonneg_left bad (show 0 ≤ g by linarith only [hh,hg]),
      mul_neg_of_neg_of_pos he (show 0<v^3 by positivity)]
  have hc : p.C < p.θ := by
    rw [theta_eq]
    exact lt_add_of_pos_right _ (div_pos (gamma_pos p hp) (k_pos p hp))
  have hrec : 2*p.q*t p.q/v = 1-1/p.A + p.q*t p.q*(1/m+1/u) := by
    have heq : g/h = (2/v-1/m-1/u) := by rw [ug,uh]; field_simp; ring
    have ht' : t p.q = p.t := by simp [t,Params.t]
    rw [ht']
    unfold g h Confinement.c₁ Confinement.c₂ at heq
    field_simp at heq ⊢
    linarith only [heq]
  have ht' : t p.q = p.t := by simp [t,Params.t]
  have hconst : p.C*v^2*m*u=p.q*p.A^2*(t p.q)^2 := by
    simpa [h,Confinement.c₂,ht'] using uh.symm
  have hadj : (1-p.q)*p.θ=(1-p.q)*p.C+p.q*(1+p.q)*(t p.q)^2 := by
    have hk : 0 < 1-p.q := k_pos p hp
    rw [theta_eq,ht']
    unfold Params.γ Params.k
    field_simp
  refine ⟨u,⟨hq,ha.2.1.2.1,hC,hc,?_,hm,hmA,huA,hv,hv₁,hadj,hconst,hrec,hAt,hnm⟩,hroot⟩
  unfold Params.k at hb
  linarith only [hb]

private def bend (m A u v y : ℝ) := P v y * ((m-y)/(A-y)) * (u-y)

private theorem force_shape {m u v y : ℝ} (h : Roots p m u v)
    (hy : 0 < y) (ha : y ≠ p.A) :
    W p y = p.C * (S p y / y) * bend m p.A u v y := by
  unfold W bend P
  rw [h y hy.ne']
  have hya := sub_ne_zero.mpr ha
  have hay := sub_ne_zero.mpr ha.symm
  field_simp
  ring

/-- Convert the height derivative to a logarithmic derivative in
ordinary position. None of the factors vanishes on this interval. -/
private theorem left_formula {m u v l : ℝ} (hp : p.indefinite)
    (hw : Wall p.q p.C p.θ p.α p.β m p.A u v) (h : Roots p m u v)
    (hl : 0 < l) (hlm : l < m) :
    Saddle.slope p l =
      -p.C*(l^2 * P v l * (m-l) * (u-l) / ((p.A-l)^2*(1+l)) *
        rate p.q m p.A u v l) := by
  have hlA := hlm.trans hw.mlt
  have hlu := hlA.trans hw.Alt
  have hv := hw.vpos
  have ha := sub_pos.mpr hlA
  have hm := sub_pos.mpr hlm
  have hu := sub_pos.mpr hlu
  have hS := S_pos p hl
  have he : W p =ᶠ[𝓝 l] (fun y => p.C*(S p y/y)*bend m p.A u v y) := by
    filter_upwards [eventually_gt_nhds hl,eventually_lt_nhds hlA] with y hy hy'
    exact force_shape h hy hy'.ne
  let DY := hasDerivAt_id' l
  have hpv : HasDerivAt (P v) (P v l * (2/(l+v)-1/l-1/(1+l))) l := by
    unfold P
    refine (((DY.add_const v).fun_pow 2).fun_div
      (DY.fun_mul (DY.const_add 1)) (by positivity)).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring
  have hmA : HasDerivAt (fun y => (m-y)/(p.A-y))
      (-((m-l)/(p.A-l)) * ((p.A-m)/((p.A-l)*(m-l)))) l := by
    refine ((DY.const_sub m).fun_div (DY.const_sub p.A) ha.ne').congr_deriv ?_
    field_simp
    ring
  have hs : HasDerivAt (fun y => S p y / y) ((S p l/l)*(-p.q/l)) l := by
    refine ((S_deriv p hl).fun_div DY hl.ne').congr_deriv ?_
    unfold Sd Params.k
    field_simp
    ring
  have hder : HasDerivAt (W p) (p.C*(S p l/l)*bend m p.A u v l *
      rate p.q m p.A u v l) l := by
    apply HasDerivAt.congr_of_eventuallyEq _ he
    unfold bend
    refine ((hs.const_mul p.C).fun_mul ((hpv.fun_mul hmA).fun_mul
      (DY.const_sub u))).congr_deriv ?_
    unfold rate
    field_simp
    ring
  have eq := (W_deriv p hp hl hlA.ne).unique hder
  unfold heightD bend at eq
  field_simp at eq ⊢
  linarith only [eq]

private theorem critical {m u v : ℝ} (hp : p.indefinite) (ha : p.admissible)
    (hb : (1+p.A)*125*p.k*p.θ/32 < p.β)
    (hw : Wall p.q p.C p.θ p.α p.β m p.A u v) (h : Roots p m u v)
    (s : Flights p) (hs : s.e.duration ≤ s.i.duration) :
    ∃ l, Critical p.q m p.A u v l := by
  obtain ⟨l,n,hl,hlA,_,_,eqw,hw₀,eqs⟩ := inside hp ha hb s hs
  have hC := hp.2.1
  have hv := hw.vpos
  have hlS := S_pos p hl
  have hlP := P_pos hv hl
  have hAl := sub_pos.mpr hlA
  have hul := sub_pos.mpr (hlA.trans hw.Alt)
  have hwl : 0 < W p l := eqw ▸ hw₀
  have e₁ := force_shape h hl hlA.ne
  have hlm : l < m := by
    rw [e₁,bend] at hwl
    have h' : 0 < (p.C * (S p l/l) * P v l * (u-l)/(p.A-l)) * (m-l) := by
      convert hwl using 1; ring
    exact sub_pos.mp (pos_of_mul_pos_right h' (by positivity))
  refine ⟨l,hl,hlm,?_⟩
  rw [left_formula hp hw h hl hlm] at eqs
  unfold Params.k at eqs
  apply le_of_mul_le_mul_left (a:=p.C) _ hC
  linarith only [eqs]

/-- No root count, force data or angular exceptions are required.
The only conditions beyond the physical return and marked sink
are a multiple nullcline zero at a negative ordinate. -/
theorem of_return (hp : p.indefinite) {a : Plane}
    (hm : p.field.attractingFocus a) (hy : 0 < a.2)
    {Γ : Orbit} {D : ℝ → ℝ} {r : ℝ} (hΓ : Γ ∈ p.field.nest a)
    (hP : ReturnAt p.field Γ D r) (hn : deriv D r ≤ 1)
    {v : ℝ} (hv : 0 < v) (hR : p.R (-v) = 0) (hd : deriv p.R (-v) = 0) :
    ∃ u l, Wall p.q p.C p.θ p.α p.β a.2 p.A u v ∧ Roots p a.2 u v ∧
      Critical p.q a.2 p.A u v l := by
  obtain ⟨ha,hb⟩ := ChamberHigh.indefinite_sink hp hm hy hΓ hP hn
  have hmA := p.focus_ordinate ha hm hy
  have hzero := hm.1.1
  have he := congrArg Prod.snd hzero
  rw [p.field_eval] at he
  change a.1*a.2 + p.A/(1+2*p.q) = 0 at he
  have hz : a = (p.xNull a.2,a.2) := by
    refine Prod.ext ?_ rfl
    dsimp only
    rw [p.xNull_eq,eq_div_iff hy.ne']
    unfold Params.t
    rw [div_eq_mul_inv] at he
    linarith only [he]
  rw [hz,p.field_nullcline hy.ne'] at hzero
  obtain ⟨u,hw,h⟩ := wall hp ha hb hy hmA (congrArg Prod.fst hzero) hv hR hd
  have hr := p.saddleRange_of_positive hp.1 hp.2.2.1 hp.2.2.2
  obtain ⟨_,_,d,hed⟩ := flights_of_return hr (Confinement.upper_orbit hP.periodic hΓ.2.2 hm.1.1 hy) hP
  let s := d.paired hr
  have hs : s.e.duration ≤ s.i.duration := by
    rw [hed,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hn
    exact hn
  obtain ⟨l,hc⟩ := critical hp ha hb hw h s hs
  exact ⟨u,l,hw,h,hc⟩

open MeasureTheory

private def K₁ (p : Params) (v : ℝ) := v/(p.A+v)
def c (p : Params) := 1+2*p.q
def scale (p : Params) := p.α * d p.q p.A p.A
def r₁ (p : Params) := (p.A-1)/p.q*p.θ + (p.α+p.β)/p.k
def r₀ (p : Params) := 2*p.θ*p.A/(1+p.q) + 2*p.α/(1+p.q) - 2*p.β/p.k
def rδ (p : Params) := p.β*d p.q p.A (-1)
def amount (p : Params) (y : ℝ) := r₁ p*y+r₀ p-rδ p*δ p.q y
private def deficit (p : Params) (v y : ℝ) := K₁ p v*(1+c p*y)-amount p y/scale p

private theorem scale_pos (hp : p.admissible) : 0 < scale p := by
  have hq := hp.2.1.1
  have hk : 0 < 1-p.q := by linarith only [hp.2.1.2.1]
  have hA := hp.1
  have hA₁ : 0 < p.A-1 := by linarith only [p.A_gt hp]
  unfold scale d
  exact mul_pos hp.2.2.1 (by positivity)

private theorem deficit_nonneg (hp : p.admissible)
    (hw : Wall p.q p.C p.θ p.α p.β m p.A u v)
    (hc : Critical p.q m p.A u v l) (hv : v ≤ 2*p.q*p.t) {y : ℝ} (hy : 0 < y) :
    0 ≤ deficit p v y := by
  have hq := hw.qpos
  have hk : 0 < 1-p.q := by linarith only [hw.qlt]
  have hA := hp.1
  have hv' := hw.vpos
  have ha := hp.2.2.1
  have hd : 0 < d p.q p.A p.A := pos_of_mul_pos_right (scale_pos hp) ha.le
  have h₁ : v ≤ 2*p.q*t p.q := by simpa [t,Params.t] using hv
  have id : (1-p.q)*d p.q p.A p.A * deficit p v y =
      H p.q p.α p.β p.A*δ p.q y - B p.q p.θ p.α p.β p.A v*y - D p.q p.θ p.α p.β p.A v := by
    unfold deficit K₁ c amount scale H B D Λ r₁ r₀ rδ B₁ C₁ Params.k t
    field_simp
    ring
  apply nonneg_of_mul_nonneg_right _ (mul_pos hk hd)
  rw [id]
  linarith only [affine_bound hw hc h₁ hy]

private def a (p : Params) (u v : ℝ) := p.A*p.t/(u*v)
private def line (p : Params) (u v y : ℝ) := a p u v * (u-v-y)
def Q (p : Params) (z : Plane) := z.1*z.2+p.A*p.t

theorem Q_eq (p : Params) (z : Plane) : (p.field.eval z).2=Q p z := by
  rw [p.field_eval]
  simp only [Q,Params.t,div_eq_mul_inv]

private theorem normal_pos (hp : p.indefinite)
    (hw : Wall p.q p.C p.θ p.α p.β m p.A u v)
    (hv₂ : v ≤ 2*p.q*p.t) : 0 < p.C-a p u v-p.k*(a p u v)^2 := by
  have hq := hp.2.2.1
  have hA := hp.1
  have hk := k_pos p hp
  have ht := t_pos p hp
  have hm := hw.mpos
  have hu := hA.trans hw.Alt
  have hv := hw.vpos
  have h₀ : p.C*v^2*m*u=p.q*p.A^2*p.t^2 := by
    simpa [t,Params.t] using hw.constant
  have he : p.C = a p u v*(p.q*p.A*p.t/(m*v)) := by
    unfold a; field_simp; linarith only [h₀]
  have hrec : 1/p.A ≤ p.q*p.t*(1/m+1/u) := by
    have hr := hw.reciprocal
    rw [show t p.q=p.t by simp [t,Params.t]] at hr
    linarith only [hr,(le_div_iff₀ hv).mpr (show 1*v ≤ 2*p.q*p.t by linarith)]
  have hma : (1+p.q)*m < p.q*p.A := by
    have hg : 1/p.A < p.q*p.t*(1/m+1/p.A) :=
      hrec.trans_lt (by gcongr; exact hw.Alt)
    unfold Params.t at hg
    field_simp at hg
    linarith only [hg]
  have h₁ : (1+p.q)*p.t/v < p.q*p.A*p.t/(m*v) := by
    field_simp
    linarith only [hma]
  have h₂ : a p u v < p.t/v := by
    unfold a; field_simp; linarith only [hw.Alt]
  have h₃ : 1 + p.k * (p.t/v) ≤ (1+p.q)*p.t/v := by
    unfold Params.k; field_simp; linarith only [hv₂]
  have hs : 0 < a p u v := by unfold a; positivity
  have h₄ : 1+p.k*a p u v < p.q*p.A*p.t/(m*v) := by
    linarith only [h₁,mul_lt_mul_of_pos_left h₂ hk,h₃]
  linarith only [he,mul_lt_mul_of_pos_left h₄ hs]

private theorem Qline {p : Params} (hu : 0 < u) (hv : 0 < v) (y : ℝ) :
    Q p (line p u v y,y) = a p u v*(y+v)*(u-y) := by
  unfold Q line a
  field_simp
  ring

/-- The line through the opposite root and the positive saddle
can be crossed only to the left on the orbit's projection. -/
private theorem line_velocity (hu : 0 < u) (hv : 0 < v) (h : Roots p m u v) (y : ℝ) :
    (p.field.eval (line p u v y,y)).1 + a p u v * (p.field.eval (line p u v y,y)).2 =
      (p.C-a p u v-p.k*(a p u v)^2)*(y+v)*(y-u) := by
  let f (y : ℝ) := (p.field.eval (line p u v y,y)).1 +
    a p u v*(p.field.eval (line p u v y,y)).2
  have he (s : ℝ) (hs : s ≠ 0) (h₀ : (s+v)*(s-u)=0) : f s = 0 := by
    have hnull : line p u v s = p.xNull s := by
      have hh := Qline (p:=p) hu hv s
      unfold Q at hh
      rw [p.xNull_eq,eq_div_iff hs]
      linear_combination hh - a p u v * h₀
    have hr : p.R s = 0 := by
      rw [h s hs,show p.C*(s+v)^2*(s-m)*(s-u) = p.C*(s+v)*(s-m)*((s+v)*(s-u)) by ring,h₀]
      simp
    simp only [f,hnull,p.field_nullcline hs,hr,mul_zero,add_zero]
  have hu₀ := he u hu.ne' (by ring)
  have hv₀ := he (-v) (neg_ne_zero.mpr hv.ne') (by ring)
  have hi : (u+v) * f y = (u+v) * ((p.C-a p u v-p.k*(a p u v)^2)*(y+v)*(y-u))
      + (y+v)*f u + (u-y)*f (-v) := by
    simp only [f,p.field_eval,line,Params.k]
    ring
  rw [hu₀,hv₀,mul_zero,mul_zero,add_zero,add_zero] at hi
  exact mul_left_cancel₀ (add_pos hu hv).ne' hi

private theorem secant_bound (hp : p.indefinite) {z : Plane}
    (hw : Wall p.q p.C p.θ p.α p.β z.2 p.A u v) (h : Roots p z.2 u v)
    (hv₂ : v ≤ 2*p.q*p.t) (L : Loop p.field)
    (hz : Surrounds (range L.z) z) (he : p.field.eval z=0)
    (hy : ∀ s, 0 < (L.z s).2) (s : ℝ) :
    K₁ p v * c p * Q p (L.z s) < (1-K₁ p v)*((L.z s).2+v) := by
  have hu := hp.1.trans hw.Alt
  have hv := hw.vpos
  have hA := hp.1
  have hq := hp.2.2.1
  have ht := t_pos p hp
  have ha : 0 < a p u v := by unfold a; positivity
  have hc : 0 < c p := by unfold c; positivity
  have hK : 0 < K₁ p v := by unfold K₁; positivity
  obtain ⟨S⟩ := hor.nonempty_span L (hor_T p)
  have top : (L.z S.b).2 < u := by
    by_contra! hn
    have bad := (Saddle.restoring_signs L (by positivity) hy S z hz he).2 u
      ⟨hw.mlt.trans hw.Alt,hn⟩
    simp [h u hu.ne'] at bad
  have high (t : ℝ) : (L.z t).2 < u := by
    have h₁ := S.hi t
    simp only [Perko.Chart.height] at h₁
    exact h₁.trans_lt top
  let X (t : ℝ) := (L.z t).1
  let Y (t : ℝ) := (L.z t).2
  let g (t : ℝ) := X t - line p u v (Y t)
  let d₀ (t : ℝ) := (p.field.eval (L.z t)).1 + a p u v*(p.field.eval (L.z t)).2
  have hdX (t : ℝ) : HasDerivAt X (p.field.eval (L.z t)).1 t :=
    by simpa [X] using (L.ode t).hasFDerivAt.fst.hasDerivAt
  have hdY (t : ℝ) : HasDerivAt Y (p.field.eval (L.z t)).2 t :=
    by simpa [Y] using (L.ode t).hasFDerivAt.snd.hasDerivAt
  have hdg (t : ℝ) : HasDerivAt g (d₀ t) t := by
    refine ((hdX t).fun_sub (((hdY t).const_sub (u-v)).const_mul (a p u v))).congr_deriv ?_
    unfold d₀
    ring
  have hb (t : ℝ) (htg : g t=0) : d₀ t < 0 := by
    have hL : L.z t = (line p u v (Y t),Y t) := Prod.ext (sub_eq_zero.mp htg) rfl
    unfold d₀
    rw [hL,line_velocity hu hv h]
    exact mul_neg_of_pos_of_neg
      (mul_pos (normal_pos hp hw hv₂) (add_pos (hy t) hv)) (sub_neg.mpr (high t))
  have hT : Y (s-L.T)=Y s := by
    have := L.per (s-L.T)
    rw [sub_add_cancel] at this
    exact congrArg Prod.snd this.symm
  obtain ⟨i,hi,hi'⟩ := exists_deriv_eq_zero (sub_lt_self s L.pos)
    (fun t _ => (hdY t).continuousAt.continuousWithinAt) hT
  rw [(hdY i).deriv,Q_eq] at hi'
  have hi₀ : g i ≤ 0 := by
    have hx := Qline (p:=p) hu hv (Y i)
    unfold Q at hx hi'
    apply nonpos_of_mul_nonpos_left (b:=Y i) _ (hy i)
    unfold g X Y at *
    linarith only [hi',hx,mul_pos (mul_pos ha (add_pos (hy i) hv)) (sub_pos.mpr (high i))]
  have hgs := Barriers.fence (fun t _ => hdg t) hi₀ (fun t _ => hb t) s ⟨hi.2,le_rfl⟩
  have hQ : Q p (L.z s) < a p u v*(Y s+v)*(u-Y s) := by
    rw [←Qline hu hv]
    unfold Q
    change X s*Y s+p.A*p.t < line p u v (Y s)*Y s+p.A*p.t
    exact add_lt_add_left (mul_lt_mul_of_pos_right (sub_neg.mp hgs) (hy s)) _
  calc
    _ < K₁ p v * c p * (a p u v*(Y s+v)*(u-Y s)) := by gcongr
    _ < K₁ p v * c p * (a p u v*(Y s+v)*u) := by
      have : 0 < Y s := hy s
      gcongr; exact sub_lt_self _ this
    _ = _ := by unfold K₁ c a Params.t Y; field_simp; ring

/-- Elementary antiderivative of y^{-c} times the pointwise
deficit. Shift its constant at the damping section. -/
private def N (p : Params) (v y : ℝ) :=
  (y*((r₀ p/scale p-K₁ p v)/(2*p.q)) +
   y^2*((c p*K₁ p v-r₁ p/scale p)/(1-2*p.q)) -
   (y/(1+y))*(rδ p/scale p)) / y^(c p)

private def G (p : Params) (v y : ℝ) := y^(c p)*(N p v y-N p v p.A)

private theorem DN (hp : p.admissible) (v : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (N p v) (deficit p v y/y^(c p)) y := by
  have hq := hp.2.1.1
  have hq₂ : 0 < 1-2*p.q := by linarith only [hp.2.1.2.1]
  have hd := scale_pos hp
  have h₁ : 0 < 1+y := by positivity
  have h₂ : 0 < y^(c p) := by positivity
  let DY := hasDerivAt_id' y
  let H₁ := DY.mul_const ((r₀ p/scale p-K₁ p v)/(2*p.q))
  let H₂ := (DY.fun_pow 2).mul_const ((c p*K₁ p v-r₁ p/scale p)/(1-2*p.q))
  let H₃ := (DY.fun_div (DY.const_add 1) h₁.ne').mul_const (rδ p/scale p)
  refine (((H₁.fun_add H₂).fun_sub H₃).fun_div
    (Real.hasDerivAt_rpow_const (p:=c p) (.inl hy.ne')) h₂.ne').congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Real.rpow_sub hy,Real.rpow_one]
  unfold deficit amount δ
  field_simp
  unfold c
  ring

private theorem DG (hp : p.admissible) (v : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (G p v) (c p*G p v y/y+deficit p v y) y := by
  have h₂ : 0 < y^(c p) := by positivity
  refine ((Real.hasDerivAt_rpow_const (p:=c p) (.inl hy.ne')).fun_mul
    ((DN hp v hy).sub_const (N p v p.A))).congr_deriv ?_
  unfold G
  rw [Real.rpow_sub hy,Real.rpow_one]
  field_simp

private theorem Gsign (hp : p.admissible)
    (hw : Wall p.q p.C p.θ p.α p.β m p.A u v)
    (hc : Critical p.q m p.A u v l) (hv : v ≤ 2*p.q*p.t) {y : ℝ} (hy : 0 < y) :
    0 ≤ p.h y * G p v y := by
  have hN : MonotoneOn (N p v) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (DN hp v hx).continuousAt.continuousWithinAt)
      (fun x hx => (DN hp v (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(DN hp v hx').deriv]
    exact div_nonneg (deficit_nonneg hp hw hc hv hx') (by positivity)
  unfold Params.h G
  have h₁ : 0 < 1+y := by positivity
  have h₂ : 0 < y^(c p) := by positivity
  rcases le_total p.A y with h | h
  · have hΔ := sub_nonneg.mpr (hN hp.1 hy h)
    have hs := sub_nonneg.mpr h
    positivity
  have hΔ := sub_nonpos.mpr (hN hy hp.1 h)
  have hs := sub_nonpos.mpr h
  exact mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs h₁.le) hy.le)
    (mul_nonpos_of_nonneg_of_nonpos h₂.le hΔ)

/-- Smooth nullcline and adjoint formulas, including at y=A. -/
def L₀ (p : Params) (y : ℝ) :=
  -p.γ*d p.q p.A y+p.θ*y-p.β*y/(1+y)
def U (p : Params) (y : ℝ) :=
  y*d p.q p.A y*L₀ p y-p.α*(y^2/p.k-y/(1+p.q))

/-- The identities for the common nullcline need no sign of C. -/
structure Basic (p : Params) : Prop where
  apos : 0 < p.A
  qpos : 0 < p.q
  qhi : p.q < 1

theorem Basic.of_indefinite (hp : p.indefinite) : Basic p :=
  ⟨hp.1,hp.2.2.1,hp.2.2.2⟩

theorem smooth (hp : Basic p) {y : ℝ} (hy : 0 < y) :
    p.R y = p.h y*L₀ p y - p.α*(1+y) := by
  have hq := hp.qpos
  have hk := sub_pos.mpr hp.qhi
  have hk' : 0 < 1-p.q := hk
  have hd : 1+2*p.q ≠ 0 := by positivity
  unfold L₀ d Params.h
  rw [p.R_expand hy.ne',p.interpolate_j hp.apos hd,p.interpolate_e hp.apos hd,theta_eq]
  unfold Params.k Params.γ Params.t
  field_simp
  ring

theorem DU₀ (hp : Basic p) {y : ℝ} (hy : 0 < y) :
    y*d p.q p.A y*p.R y-p.h y*U p y = -scale p*y*(1+y) := by
  have hq := hp.qpos
  have hk : 0 < 1-p.q := sub_pos.mpr hp.qhi
  have hA := hp.apos
  rw [smooth hp hy]
  unfold U scale d Params.h Params.k
  field_simp
  ring

theorem dder (hp : Basic p) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (d p.q p.A) ((p.h y+p.q*d p.q p.A y)/y) y := by
  have hq := hp.qpos
  have hk : 0 < 1-p.q := sub_pos.mpr hp.qhi
  let H := hasDerivAt_id' y
  let H₀ := (H.div_const (1-p.q)).add_const ((p.A-1)/p.q)
  let H₁ := (hasDerivAt_const y p.A).fun_div (H.const_mul (1+p.q))
    (show (1+p.q)*y ≠ 0 by positivity)
  refine (H₀.fun_add H₁).congr_deriv ?_
  unfold d Params.h
  field_simp
  ring

theorem DU (hp : Basic p) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (U p) (c p*U p y/y+2*p.R y+amount p y) y := by
  have hq := hp.qpos
  have hk : 0 < 1-p.q := sub_pos.mpr hp.qhi
  let H := hasDerivAt_id' y
  let D := dder hp hy
  let F := ((D.const_mul (-p.γ)).fun_add (H.const_mul p.θ)).fun_sub
    ((H.const_mul p.β).fun_div (H.const_add 1) (show 1+y ≠ 0 by positivity))
  let J := (((H.fun_pow 2).div_const p.k).fun_sub (H.div_const (1+p.q))).const_mul p.α
  refine (((H.fun_mul D).fun_mul F).fun_sub J).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [smooth hp hy]
  unfold U L₀ amount r₀ r₁ rδ c d δ Params.h Params.k
  field_simp
  ring

theorem DQ (hp : p.indefinite) (L : Loop p.field) (s : ℝ)
    (hy : 0 < (L.z s).2) :
    HasDerivAt (fun t => Q p (L.z t))
      ((1+p.q)*(Q p (L.z s))^2/(L.z s).2 +
        p.h (L.z s).2*Q p (L.z s)+(L.z s).2*p.R (L.z s).2) s := by
  have hq := hp.2.2.1
  have hx : HasDerivAt (fun t => (L.z t).1) (p.field.eval (L.z s)).1 s :=
    by simpa using (L.ode s).hasFDerivAt.fst.hasDerivAt
  have hd : HasDerivAt (fun t => (L.z t).2) (p.field.eval (L.z s)).2 s :=
    by simpa using (L.ode s).hasFDerivAt.snd.hasDerivAt
  refine ((hx.fun_mul hd).add_const (p.A*p.t)).congr_deriv ?_
  rw [p.field_eval,p.R_expand hy.ne']
  unfold Q Params.h Params.t
  field_simp
  ring

private theorem trace (hp : p.indefinite) (z : Plane) (hy : 0 < z.2) :
    p.field.trace z = c p*Q p z/z.2 + p.h z.2 := by
  have hq := hp.2.2.1
  simp only [Field.trace,Params.field,Poly.dx,Poly.dy,c,Q,Params.t,Params.h]
  field_simp
  ring

private def φ (p : Params) (z : Plane) :=
  -(Q p z)^2/z.2+d p.q p.A z.2*Q p z+U p z.2

theorem DY {p : Params} (L : Loop p.field) (s : ℝ) :
    HasDerivAt (fun t => (L.z t).2) (Q p (L.z s)) s := by
  rw [←Q_eq]
  simpa using (L.ode s).hasFDerivAt.snd.hasDerivAt

private theorem Dφ (hp : p.indefinite) (L : Loop p.field) (s : ℝ)
    (hy : 0 < (L.z s).2) :
    HasDerivAt (fun t => φ p (L.z t))
      (p.field.trace (L.z s)*φ p (L.z s) + amount p (L.z s).2*Q p (L.z s)
        -scale p*(L.z s).2*(1+(L.z s).2)) s := by
  let Y := DY L s
  let H := DQ hp L s hy
  let h₀ := ((H.fun_pow 2).neg).fun_div Y hy.ne'
  let h₁ := ((dder (Basic.of_indefinite hp) hy).comp s Y).fun_mul H
  let h₂ := (DU (Basic.of_indefinite hp) hy).comp s Y
  refine ((h₀.fun_add h₁).fun_add h₂).congr_deriv ?_
  rw [trace hp (L.z s) hy]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply,Pi.neg_apply]
  have hh := DU₀ (Basic.of_indefinite hp) hy
  unfold φ c
  field_simp
  linear_combination (L.z s).2^2 * hh

private def prim (p : Params) (v : ℝ) (z : Plane) :=
  φ p z/scale p-K₁ p v*z.2+G p v z.2

private def signed (p : Params) (v : ℝ) (z : Plane) :=
  (1+z.2)*(K₁ p v*c p*Q p z - (1-K₁ p v)*(z.2+v))-p.h z.2*G p v z.2

private theorem Dprim (hp : p.indefinite) (ha : p.admissible) (hv : 0 < v)
    (L : Loop p.field) (s : ℝ) (hy : 0 < (L.z s).2) :
    HasDerivAt (fun t => prim p v (L.z t))
      (p.field.trace (L.z s)*prim p v (L.z s)+signed p v (L.z s)) s := by
  let h₀ := (Dφ hp L s hy).div_const (scale p)
  let h₁ := (DY L s).const_mul (K₁ p v)
  let h₂ := (DG ha v hy).comp s (DY L s)
  refine ((h₀.fun_sub h₁).fun_add h₂).congr_deriv ?_
  have hA := hp.1
  have hscale := scale_pos ha
  rw [trace hp (L.z s) hy]
  unfold prim signed deficit Params.h K₁
  field_simp
  ring

private theorem prim_negative (hp : p.indefinite) (ha : p.admissible) {z : Plane}
    (hw : Wall p.q p.C p.θ p.α p.β z.2 p.A u v)
    (hc : Critical p.q z.2 p.A u v l) (hv₂ : v ≤ 2*p.q*p.t)
    (L : Loop p.field) (hz : Surrounds (range L.z) z)
    (he : p.field.eval z=0) (hy : ∀ s, 0 < (L.z s).2) :
    ∃ b : ℝ, prim p v (L.z b) < 0 := by
  obtain ⟨S⟩ := hor.nonempty_span L (hor_T p)
  obtain ⟨s,hs⟩ := (hor.surrounds_level hz).1
  have hlo : (L.z S.a).2 < z.2 := by
    simpa only [Perko.Chart.height] using (S.lo s).trans_lt hs
  have hQ : Q p (L.z S.a)=0 := by
    simpa only [Perko.Chart.height,Q_eq] using S.bottom
  have hq := ha.2.1.1
  have hk : 0 < 1-p.q := k_pos p hp
  have hA := ha.1
  have hA₁ : 0 < p.A-1 := by linarith only [p.A_gt ha]
  have hh := hy S.a
  have hR := (Saddle.restoring_signs L (by positivity) hy S z hz he).1 _ ⟨le_rfl,hlo⟩
  have hd : 0 < d p.q p.A (L.z S.a).2 := by unfold d; positivity
  have hm : p.h (L.z S.a).2 < 0 := by
    unfold Params.h
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr (hlo.trans hw.mlt)) (by positivity)) hh
  have hK : 0 < K₁ p v := by have := hw.vpos; unfold K₁; positivity
  have hsca := scale_pos ha
  have hU : U p (L.z S.a).2 < 0 := by
    by_contra! bad
    have h₁ := mul_nonpos_of_nonpos_of_nonneg hm.le bad
    have h₂ : 0 < scale p*(L.z S.a).2*(1+(L.z S.a).2) := by positivity
    linarith only [DU₀ (Basic.of_indefinite hp) hh,h₁,h₂,mul_pos (mul_pos hh hd) hR]
  have hG : G p v (L.z S.a).2 ≤ 0 := by
    by_contra! bad
    exact (Gsign ha hw hc hv₂ hh).not_gt (mul_neg_of_neg_of_pos hm bad)
  refine ⟨S.a,?_⟩
  simp only [prim,φ,hQ,zero_pow (by decide : 2≠0),neg_zero,zero_div,mul_zero,zero_add]
  linarith only [hG,mul_pos hK hh,div_neg_of_neg_of_pos hU hsca]

private def weight {p : Params} (L : Loop p.field) (s : ℝ) :=
  Real.exp (-(∫ u in 0..s, p.field.trace (L.z u)))

private theorem dweight {p : Params} (L : Loop p.field) (s : ℝ) :
    HasDerivAt (weight L) (weight L s * -p.field.trace (L.z s)) s := by
  have hc : Continuous (fun u => p.field.trace (L.z u)) := by
    have := L.continuous
    unfold Field.trace Poly.dx Poly.dy
    fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg.exp

private theorem prim_decreasing (hp : p.indefinite) (ha : p.admissible) {z : Plane}
    (hw : Wall p.q p.C p.θ p.α p.β z.2 p.A u v)
    (hc : Critical p.q z.2 p.A u v l) (h : Roots p z.2 u v) (hv₂ : v ≤ 2*p.q*p.t)
    (L : Loop p.field) (hz : Surrounds (range L.z) z)
    (he : p.field.eval z=0) (hy : ∀ s, 0 < (L.z s).2) :
    StrictAnti (fun s => weight L s * prim p v (L.z s)) := by
  apply strictAnti_of_deriv_neg
  intro s
  have hd : HasDerivAt (fun t => weight L t * prim p v (L.z t))
      (weight L s * signed p v (L.z s)) s := by
    refine ((dweight L s).fun_mul (Dprim hp ha hw.vpos L s (hy s))).congr_deriv ?_
    ring
  rw [hd.deriv]
  apply mul_neg_of_pos_of_neg (Real.exp_pos _)
  unfold signed
  have hb := secant_bound hp hw h hv₂ L hz he hy s
  have hh := mul_neg_of_pos_of_neg (show 0 < 1+(L.z s).2 by linarith only [hy s])
    (sub_neg.mpr hb)
  linarith only [hh,Gsign ha hw hc hv₂ (hy s)]


/-- At any phase the primitive is negative by monotonicity from
an earlier turn. At the end of the period its weight is the inverse
multiplier, so strict decrease requires a multiplier below one. -/
private theorem return_lt (hp : p.indefinite) (ha : p.admissible) {z : Plane}
    (hw : Wall p.q p.C p.θ p.α p.β z.2 p.A u v)
    (hc : Critical p.q z.2 p.A u v l) (h : Roots p z.2 u v) (hv₂ : v ≤ 2*p.q*p.t)
    (hm : p.field.attractingFocus z) (hy : 0 < z.2) {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (hr : ReturnAt p.field Γ P r) (hz : Surrounds Γ z) : deriv P r < 1 := by
  have huu := Confinement.upper_orbit hr.periodic hz hm.1.1 hy
  obtain ⟨T,hT,y,hy',hper,hrg,hno,hder⟩ := hr.multiplier
  let L : Loop p.field := ⟨y,hy',⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  have hL : Surrounds (range L.z) z := hrg.symm ▸ hz
  have hyL : ∀ s, 0 < (L.z s).2 := fun s => huu (hrg ▸ mem_range_self (f:=y) s)
  have hdec := prim_decreasing hp ha hw hc h hv₂ L hL hm.1.1 hyL
  obtain ⟨b,hb⟩ := prim_negative hp ha hw hc hv₂ L hL hm.1.1 hyL
  have he (i : ℕ) : L.z (b-(i:ℝ)*L.T) = L.z b := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := L.per (b-((i+1:ℕ):ℝ)*L.T)
      rw [show b-((i+1:ℕ):ℝ)*L.T+L.T= b-(i:ℝ)*L.T by push_cast; ring,ih] at h
      exact h.symm
  obtain ⟨i,hi⟩ := exists_nat_gt (b/L.T)
  have hz₀ := hdec (sub_neg.mpr ((div_lt_iff₀ L.pos).mp hi))
  have hh := hdec L.pos
  have hw₀ : weight L 0=1 := by simp [weight]
  have hper₀ : L.z L.T=L.z 0 := by simpa using L.per 0
  simp only [hw₀,one_mul,he i] at hz₀
  simp only [hw₀,one_mul,hper₀] at hh
  have hm₀ : prim p v (L.z 0) < 0 := hz₀.trans (mul_neg_of_pos_of_neg (Real.exp_pos _) hb)
  have hwT : 1 < weight L L.T := by
    by_contra! bad
    linarith only [hh,mul_le_mul_of_nonpos_right bad hm₀.le]
  rw [weight,Real.one_lt_exp_iff] at hwT
  rw [hder,Real.exp_lt_one_iff]
  exact neg_pos.mp hwT

open Confinement

/-- All periodic orbits about a strict sink are isolated. The
horizontal return is analytic through the punctured inner disk,
and has negative displacement near its origin. -/
theorem sink_cycle {F : Field} {z : Plane} {Γ : Orbit}
    (hhor : F.T (1,0) = 0) (hm : F.attractingFocus z) (hs : Surrounds Γ z) (hp : F.PeriodicOrbit Γ) :
    Γ ∈ F.nest z := by
  obtain ⟨u,_,hu,hmu⟩ := launches hp hs
  let b := u true
  have hb := disk_return hp hs hm.1.1 hhor hu (hmu true)
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 b from Ioo_mem_nhdsGT hu).and
    ((sink_sign hm).filter_mono nhdsWithin_le_nhds)).exists
  have hneg := ht' (hb t ⟨ht.1,ht.2.le⟩)
  have ha : AnalyticOnNhd ℝ (rayReturn F z) (Ioc 0 b) :=
    fun x hx => ((hb x hx).regular hm.1.1).1
  have hi : ∀ᶠ y in 𝓝[≠] b, rayReturn F z y ≠ y := by
    by_contra bad
    have h := ha.eqOn_of_preconnected_of_frequently_eq (fun _ _ => analyticAt_id)
      isPreconnected_Ioc (show b ∈ Ioc 0 b from ⟨hu,le_rfl⟩) bad
    exact hneg.ne (sub_eq_zero.mpr (h ⟨ht.1,ht.2.le⟩))
  obtain ⟨l,r,hbr,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((eventually_nhdsWithin_iff.mp hi).and (eventually_gt_nhds hu))
  let B : Retention.Chart := ⟨z,(0,-1),by simp⟩
  have hpt (x : ℝ) : B.point x = launch z x := by
    simp [B,Retention.Chart.point,Retention.Chart.dir,launch]
  have htrans : wedge (F.eval (B.point b)) B.dir ≠ 0 := by
    rw [hpt]
    simpa [wedge,B,Retention.Chart.dir] using (hb b ⟨hu,le_rfl⟩).start
  obtain ⟨U,ho,hgu,hU⟩ := Retention.crossing_open hp (hpt b ▸ hmu true) hbr htrans
  refine ⟨⟨hp,U,ho,hgu,?_⟩,hm.1.1,hs⟩
  intro Λ hΛ hsub
  have hn : Λ.Nonempty := by obtain ⟨w,_,_,_,rfl⟩ := hΛ; exact range_nonempty w
  obtain ⟨x,hx⟩ := hn
  obtain ⟨_,hpre,r,hr,rfl⟩ := hU Λ hΛ ⟨x,hx,hsub hx⟩
  rw [hpt] at hpre
  have hsur := periodic_inside hΛ hm.1 hhor hpre
  have hf := periodic_fixed hΛ hsur hm.1.1 hhor (hI hr).2 hpre
  have he : r = b := by by_contra bad; exact (hI hr).1 bad hf
  rw [he] at hpre
  exact hΛ.eq_of_mem hp hpre (hmu true)

/-- The collision bound for a single nonrepelling periodic orbit.
The orbit need not be neutral and no coefficient continuation,
moment relation or nondegeneracy on the opposite side is assumed. -/
theorem single_collision (hp : p.indefinite) {z : Plane}
    (heq : p.field.eval z=0) (hsink : p.field.trace z<0) (hy : 0 < z.2)
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hsur : Surrounds Γ z)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r ≤ 1)
    {v : ℝ} (hv : 0 < v) (hr₀ : p.R (-v)=0) (hr₁ : deriv p.R (-v)=0) :
    2*p.q*p.t < v := by
  have hm : p.field.attractingFocus z := by
    obtain ⟨y,hy',hmv,⟨T,hT,hper⟩,hg⟩ := hr.periodic
    let L : Loop p.field := ⟨y,hy',hmv,T,hT,hper⟩
    exact ⟨enclosed_good (L:=L) (hg.symm ▸ hsur) heq,hsink⟩
  have hΓ := sink_cycle (horiz p) hm hsur hr.periodic
  by_contra! hv₂
  obtain ⟨u,l,hw,h,hc⟩ := of_return hp hm hy hΓ hr hn hv hr₀ hr₁
  have ha := (ChamberHigh.indefinite_sink hp hm hy hΓ hr hn).1
  obtain ⟨u',_,hu,hmu⟩ := launches hr.periodic hΓ.2.2
  let b := u' true
  have hb := disk_return hr.periodic hΓ.2.2 hm.1.1 (horiz p) hu (hmu true)
  have hf := periodic_fixed hr.periodic hΓ.2.2 hm.1.1 (horiz p) hu (hmu true)
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 b from Ioo_mem_nhdsGT hu).and
    ((sink_sign hm).filter_mono nhdsWithin_le_nhds)).exists
  have hti := ht' (hb t ⟨ht.1,ht.2.le⟩)
  let f := delta p.field z
  have hh (x : ℝ) (hx : x∈Icc t b) := hb x ⟨ht.1.trans_le hx.1,hx.2⟩
  have hneg (x : ℝ) (hx : x∈Icc t b) (he : f x=0) : deriv f x<0 := by
    obtain ⟨Λ,hΛ,hP⟩ := (hh x hx).orbit hm.1.1 (sub_eq_zero.mp he)
    have hm' := (show launch z x ∈ Λ ∩ markRay z from hΛ.symm ▸ mem_singleton _).1
    have hz := periodic_inside hP.periodic hm.1 (horiz p) hm'
    have hlt := return_lt hp ha hw hc h hv₂ hm hy hP hz
    unfold f
    rw [delta_eq (hh x hx) hm.1.1,sub_neg]
    exact hlt
  have hdif (x : ℝ) (hx : x∈Icc t b) : HasDerivAt f (deriv f x) x :=
    ((((hh x hx).regular hm.1.1).1.differentiableAt).sub differentiableAt_id).hasDerivAt
  have hbad := Barriers.fence hdif hti.le hneg b ⟨ht.2,le_rfl⟩
  exact hbad.ne (sub_eq_zero.mpr hf)

#print axioms exterior_slope
#print axioms of_return
#print axioms sink_cycle
#print axioms single_collision

end ChamberCollision



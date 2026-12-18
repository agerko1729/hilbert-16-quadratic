/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberSecant.lean from the manuscript archive.
   Only imports have been renamed. -/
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
namespace ChamberSecant


/-- Parameter range of the signed moment interpolation. -/
structure Shape (p q b : ℝ) : Prop where
  nz : q ≠ 0
  qlo : -1/2 < q
  qhi : q < 1/3
  plo : 2*(2-q)/5 < p
  phi : p < 1
  pK : p < 1-q
  b0 : 0 ≤ b
  b1 : q*b ≤ 1-q-p

def m (p q : ℝ) := 1-q-p
def d (p q : ℝ) := 2*p-1-q
def x (p z : ℝ) := z*(1-p)/(p*(1-z))
def phi (q y : ℝ) := (y^q-1)/q
def B (p q z : ℝ) := if z=1 then 0 else if z=p then 1/p else phi q (x p z)/(p*(x p z-1))
def T (p q w : ℝ) := (1+w*B p q w)/(w-m p q)
def Z (p q z : ℝ) := z^2-(p+2*m p q)*z-2*p*(1+m p q)*q/d p q
def P (p q b z : ℝ) := (x p z)^q*(z*(1+m p q-z)-q*b/z)
def V (p q b t z : ℝ) := -(P p q b z + Z p q z)/q + t*Z p q z
def W (p q b t z : ℝ) := (1-z)*V p q b t z

variable {p q b : ℝ} (R : Shape p q b)


namespace Shape
include R
theorem p0 : 0 < p := by linarith [R.plo,R.qhi]
theorem d0 : 0 < d p q := by unfold d; linarith [R.plo,R.qhi]
theorem m0 : 0 < m p q := by unfold m; linarith [R.pK]
theorem mp : m p q < p := by unfold m; linarith [R.plo,R.qlo]
theorem x0 {z : ℝ} (h : z ∈ Ioo 0 1) : 0 < x p z := by
  unfold x
  exact div_pos (mul_pos h.1 (sub_pos.mpr R.phi)) (mul_pos R.p0 (sub_pos.mpr h.2))
theorem x_eq : x p p = 1 := by
  unfold x
  exact div_self (mul_pos R.p0 (sub_pos.mpr R.phi)).ne'
theorem xmono : StrictMonoOn (x p) (Ioo 0 1) := by
  intro v hv w hw hlt
  unfold x
  apply (div_lt_div_iff₀ (mul_pos R.p0 (sub_pos.mpr hv.2))
    (mul_pos R.p0 (sub_pos.mpr hw.2))).mpr
  nlinarith only [mul_pos (mul_pos R.p0 (sub_pos.mpr R.phi)) (sub_pos.mpr hlt)]
theorem xne {z : ℝ} (hz : z ∈ Ioo 0 1) (hne : z ≠ p) : x p z ≠ 1 :=
  fun he => hne (R.xmono.injOn hz ⟨R.p0,R.phi⟩ (he.trans R.x_eq.symm))
theorem x_gt {z : ℝ} (hp : p < z) (h1 : z < 1) : 1 < x p z :=
  R.x_eq ▸ R.xmono ⟨R.p0,R.phi⟩ ⟨R.p0.trans hp,h1⟩ hp
end Shape

private theorem phi_deriv (hn : q ≠ 0) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (phi q) (v^(q-1)) v := by
  have hd : HasDerivAt (phi q) ((q*v^(q-1))/q) v :=
    ((Real.hasDerivAt_rpow_const (Or.inl hv.ne')).sub_const 1).div_const q
  rwa [mul_div_cancel_left₀ _ hn] at hd

private theorem power_concave (hn : q ≠ 0) (hq : q < 1) :
    StrictConcaveOn ℝ (Ioi 0) (phi q) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi _)
  · exact fun _ hv => (phi_deriv hn hv).continuousAt.continuousWithinAt
  intro x hx y hy h
  rw [(phi_deriv hn (interior_subset hx)).deriv, (phi_deriv hn (interior_subset hy)).deriv]
  exact Real.rpow_lt_rpow_of_neg (interior_subset hx) h (sub_neg.mpr hq)


private theorem phi_range (hn : q ≠ 0) (hq : q < 1) {y : ℝ} (hy : 1 < y) :
    0 < phi q y/(y-1) ∧ phi q y/(y-1) < 1 := by
  obtain ⟨v,hv,hv'⟩ := exists_deriv_eq_slope (phi q) hy
    (fun x hx => (phi_deriv hn (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => (phi_deriv hn (by linarith [hx.1])).differentiableAt.differentiableWithinAt)
  have hv0 : 0 < v := by linarith [hv.1]
  rw [(phi_deriv hn hv0).deriv, show phi q 1 = 0 by simp [phi], sub_zero] at hv'
  rw [← hv']
  refine ⟨by positivity, ?_⟩
  simpa using Real.rpow_lt_rpow_of_neg zero_lt_one hv.1 (sub_neg.mpr hq)

theorem Shape.Brange (R : Shape p q b) {w : ℝ} (hpw : p < w) (hw : w ≤ 1) :
    0 ≤ B p q w ∧ B p q w < 1/p := by
  have hp := R.p0
  rcases eq_or_lt_of_le hw with rfl | hw
  · simp [B,hp]
  obtain ⟨hl,hu⟩ := phi_range R.nz (by linarith [R.qhi]) (R.x_gt hpw hw)
  rw [B,ite_eq_right hw.ne,ite_eq_right hpw.ne',mul_comm p,← div_div]
  exact ⟨(div_pos hl hp).le, (div_lt_div_iff_of_pos_right hp).mpr hu⟩

private theorem Banti (R : Shape p q b) {z w : ℝ} (hz : z ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1)
    (h1 : z ≠ p) (h2 : w ≠ p) (hl : z < w) : B p q w < B p q z := by
  have H := (power_concave R.nz (by linarith [R.qhi])).neg.secant_strict_mono
    (show (1:ℝ) ∈ Ioi 0 by norm_num) (R.x0 hz) (R.x0 hw) (R.xne hz h1) (R.xne hw h2)
    (R.xmono hz hw hl)
  simp only [Pi.neg_apply,show phi q 1 = 0 by simp [phi],neg_zero,sub_zero,neg_div,
    neg_lt_neg_iff] at H
  simp only [B,ite_eq_right hw.2.ne,ite_eq_right h2,ite_eq_right hz.2.ne,ite_eq_right h1]
  rw [mul_comm p,← div_div,mul_comm p,← div_div]
  exact (div_lt_div_iff_of_pos_right R.p0).mpr H

private theorem Bdrop (R : Shape p q b) {z w : ℝ} (hz : z ∈ Ioc 0 1) (hpw : p < w)
    (hw1 : w < 1) (h1 : z ≠ p) (h2 : z ≠ w) : (B p q z-B p q w)/(z-w) ≤ 0 := by
  have hw : w ∈ Ioo 0 1 := ⟨R.p0.trans hpw,hw1⟩
  rcases eq_or_lt_of_le hz.2 with rfl | hr
  · rw [B,ite_eq_left rfl]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [(R.Brange hpw hw1.le).1])
      (by linarith)
  rcases lt_or_gt_of_ne h2 with hn | hn
  · exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (Banti R ⟨hz.1,hr⟩ hw h1 hpw.ne' hn).le) (sub_nonpos.mpr hn.le)
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Banti R hw ⟨hz.1,hr⟩ hpw.ne' h1 hn).le) (sub_nonneg.mpr hn.le)


private theorem tangent_neg {x e : ℝ} (hx : 0 < x) (he : e ≤ 0) :
    1+e*(x-1) ≤ x^e := by
  rw [Real.rpow_def_of_pos hx]
  nlinarith only [mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos hx) he,
    Real.add_one_le_exp (Real.log x*e)]

/-- The coefficient of b in V, normalized to one at x=1, lies
    above its tangent there. This tangent vanishes at the target. -/
theorem tangent (R : Shape p q b) {v : ℝ} (hv : 0 < v) :
    1-m p q*(v-1) ≤ (p*v+1-p)*v^(q-1) := by
  have p0 := R.p0
  have p1 := R.phi
  have hv' : 0 < p*v+1-p := by linarith [mul_pos p0 hv]
  rcases le_total q 0 with hq | hq
  · have hA := mul_le_mul_of_nonneg_left (tangent_neg hv hq) p0.le
    have hB := mul_le_mul_of_nonneg_left (tangent_neg hv (show q-1 ≤ 0 by linarith))
      (sub_nonneg.mpr p1.le)
    have hh : v^q = v*v^(q-1) := by
      conv_lhs => rw [show q=1+(q-1) by ring, Real.rpow_add hv,Real.rpow_one]
    rw [hh] at hA
    unfold m
    nlinarith only [hA,hB]
  have hk : 0 < 1-q := by linarith [R.qhi]
  have hm := R.m0
  have hvpow : 0 < v^(1-q) := Real.rpow_pos_of_pos hv _
  rw [show q-1=-(1-q) by ring, Real.rpow_neg hv.le, ← div_eq_mul_inv,le_div_iff₀ hvpow]
  let X := 1-m p q*(v-1)
  change X*v^(1-q) ≤ p*v+1-p
  rcases le_total X 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hvpow.le).trans hv'.le
  have hb := rpow_one_add_le_one_add_mul_self (s := v-1) (p := 1-q) (by linarith) hk.le (by linarith)
  rw [show 1+(v-1)=v by ring] at hb
  refine (mul_le_mul_of_nonneg_left hb h).trans ?_
  have he : X*(1+(1-q)*(v-1)) = p*v+1-p-m p q*(1-q)*(v-1)^2 := by unfold X m; ring
  rw [he]
  exact sub_le_self _ (by positivity)


private theorem delta (R : Shape p q b) {z : ℝ} (hz : z < 1) :
    x p z-1=(z-p)/(p*(1-z)) := by
  unfold x
  field_simp [R.p0.ne', (sub_pos.mpr hz).ne']
  ring

private theorem Bform (R : Shape p q b) {z : ℝ} (hz : z ∈ Ioc 0 1) :
    (x p z)^q*(1-z) = 1-z+q*(z-p)*B p q z := by
  rcases eq_or_lt_of_le hz.2 with rfl | hz1
  · simp [B]
  by_cases H : z=p
  · subst z; simp [R.x_eq]
  rw [B,ite_eq_right hz1.ne,ite_eq_right H,delta R hz1,phi]
  field_simp [R.p0.ne',(sub_ne_zero.mpr H),R.nz,(sub_pos.mpr hz1).ne']
  ring

def atom (p q z : ℝ) := (x p z)^q*(1-z)/z

private def base (p q t z : ℝ) :=
  (1-z)*(2*p*(1+m p q)/d p q-z+t*Z p q z)+(z-p)*B p q z*(z*(z-1-m p q))

private theorem W_form (R : Shape p q b) {t z : ℝ} (hz : z ∈ Ioc 0 1) :
    W p q b t z = base p q t z + b*atom p q z := by
  have hid : (1-z)*P p q b z =
      (1-z + q*(z-p)*B p q z)*(z*(1+m p q-z)) - q*b*atom p q z := by
    rw [← Bform R hz]
    unfold P atom
    ring
  unfold W V base
  rw [show (1-z)*(-(P p q b z + Z p q z)/q + t*Z p q z) =
       -((1-z)*P p q b z + (1-z)*Z p q z)/q+(1-z)*t*Z p q z by ring,hid]
  unfold Z
  field_simp [R.nz, R.d0.ne']
  unfold m
  ring

private theorem atom_tangent (R : Shape p q b) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (1-p)/p-(1-q)*(z-p)/p^2 ≤ atom p q z := by
  have hp := R.p0
  have h1 := sub_pos.mpr R.phi
  have hz0 := hz.1
  have hz1 := sub_pos.mpr hz.2
  have hv := R.x0 hz
  have H := mul_le_mul_of_nonneg_right (tangent R hv) (show 0 ≤ (1-z)/p by positivity)
  rw [Real.rpow_sub hv, Real.rpow_one, delta R hz.2] at H
  convert H using 1
  · unfold m; field_simp; ring
  · unfold atom
    generalize (x p z)^q = y
    unfold x
    field_simp; ring

def DD (f : ℝ → ℝ) (z p w : ℝ) : ℝ :=
  ((f z-f p)/(z-p)-(f w-f p)/(w-p))/(z-w)


private theorem DD_base (R : Shape p q b) {t z w : ℝ} (h1 : z ≠ p)
    (h2 : w ≠ p) (h3 : z ≠ w) :
    DD (base p q t) z p w =
      1 + t*(1+2*m p q-z-w) + B p q w*(z+w-1-m p q) +
        z*(z-1-m p q)*((B p q z-B p q w)/(z-w)) := by
  unfold DD base Z
  field_simp [sub_ne_zero.mpr h1,sub_ne_zero.mpr h2,sub_ne_zero.mpr h3,R.d0.ne']
  ring

private theorem DD_atom (R : Shape p q b) {z w : ℝ} (hz : z ∈ Ioc 0 1) (hw : w ∈ Ioc 0 1)
    (h1 : z ≠ p) (h2 : w ≠ p) (h3 : z ≠ w) :
    DD (atom p q) z p w = (1/p - q*B p q w)/(z*w) + q/z*((B p q z-B p q w)/(z-w)) := by
  unfold DD atom
  rw [Bform R hz,Bform R hw,R.x_eq,Real.one_rpow]
  field_simp [sub_ne_zero.mpr h1,sub_ne_zero.mpr h2,sub_ne_zero.mpr h3,
    R.p0.ne',hz.1.ne',hw.1.ne']
  ring

private theorem DD_atom_left (R : Shape p q b) {z w : ℝ} (hz0 : 0 < z) (hz : z < p)
    (hw : p < w) (hw1 : w < 1) : 0 ≤ DD (atom p q) z p w := by
  have hl := atom_tangent R ⟨hz0,hz.trans R.phi⟩
  have hr := atom_tangent R ⟨R.p0.trans hw,hw1⟩
  unfold DD
  rw [le_div_iff_of_neg (show z-w < 0 by linarith),zero_mul]
  rw [sub_nonpos,show atom p q p = (1-p)/p by simp [atom,R.x_eq]]
  calc
    _ ≤ -(1-q)/p^2 := (div_le_iff_of_neg (sub_neg.mpr hz)).mpr (by
      simp only [div_eq_mul_inv] at hl ⊢
      linarith only [hl])
    _ ≤ _ := (le_div_iff₀ (sub_pos.mpr hw)).mpr (by
      simp only [div_eq_mul_inv] at hr ⊢
      linarith only [hr])

private theorem DD_W (R : Shape p q b) {t z w : ℝ} (hz : z ∈ Ioc 0 1) (hw : w ∈ Ioc 0 1) :
    DD (W p q b t) z p w = DD (base p q t) z p w + b*DD (atom p q) z p w := by
  unfold DD
  rw [W_form R hz,W_form R hw,W_form R ⟨R.p0,R.phi.le⟩]
  ring


private theorem Tprop (R : Shape p q b) {w : ℝ} (hw : p < w) (hw1 : w ≤ 1) :
    B p q w + 1 < T p q w ∧ (p-m p q)*T p q w < 2 := by
  obtain ⟨hb,hb'⟩ := R.Brange hw hw1
  have hp := R.p0
  have hm := R.m0
  have hmp : 0 < p-m p q := sub_pos.mpr R.mp
  have hmw : 0 < w-m p q := by linarith
  have ha : T p q w = B p q w+(1+m p q*B p q w)/(w-m p q) := by
    unfold T; field_simp; ring
  constructor
  · rw [ha]
    have : 1 < (1+m p q*B p q w)/(w-m p q) :=
      (lt_div_iff₀ hmw).mpr (by nlinarith only [hw1,hm,hb])
    linarith
  have ht : T p q w < 2/(p-m p q) :=
    calc
      _ = B p q w + (1+m p q*B p q w)/(w-m p q) := ha
      _ < 1/p + (1+m p q*(1/p))/(p-m p q) := by
        apply add_lt_add_of_lt_of_le hb'
        gcongr
      _ = _ := by field_simp; ring
  rw [mul_comm]
  exact (lt_div_iff₀ hmp).mp ht

private theorem main_terms (R : Shape p q b) {z w e : ℝ} (hw : p < w) (hw1 : w ≤ 1)
    (hz1 : z ≤ 1) (he : 0 ≤ e) :
    m p q-e < 1+(T p q w+e)*(1+2*m p q-z-w)+B p q w*(z+w-1-m p q) := by
  have hm := R.m0
  have ht := (Tprop R hw hw1).1
  have heq : T p q w*(w-m p q) = 1+w*B p q w :=
    div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr (R.mp.trans hw)))
  nlinarith only [heq,mul_pos hm (show 0 < T p q w-B p q w-1 by linarith),
    mul_nonneg (show 0 ≤ T p q w-B p q w by linarith) (sub_nonneg.mpr hz1),
    mul_nonneg he (show 0 ≤ 2+2*m p q-z-w by linarith)]

private theorem binder (R : Shape p q b) {z : ℝ} (hzp : p ≤ z) (hz : z ≤ 1) :
    z*(z-1-m p q)+q*b/z ≤ 0 := by
  have hp := R.p0
  have hz0 := hp.trans_le hzp
  have hm : 2*m p q < 3*z-2 := by unfold m; linarith [R.plo]
  have hm' : m p q*(1+z) ≤ z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hm.le (by linarith : 0 ≤ 1+z),
      mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0 ≤ 2+z)]
  calc
    _ ≤ z*(z-1-m p q)+m p q/z := by gcongr; exact R.b1
    _ = (1-z)*(m p q*(1+z)-z^2)/z := by field_simp; ring
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) (sub_nonpos.mpr hm')) hz0.le


/-- The strict divided-difference estimate for both signs of q.
    It also leaves room for a positive change of T at a short secant. -/
theorem interpolation (R : Shape p q b) {z w e : ℝ} (hw : p < w) (hw1 : w < 1)
    (hz : z ∈ Ioc 0 1) (hp : z ≠ p) (hne : z ≠ w) (he : 0 ≤ e) :
    m p q-e < DD (W p q b (T p q w+e)) z p w := by
  have hz0 := hz.1
  have hz1 := hz.2
  have hw0 := R.p0.trans hw
  have hm := R.m0
  have hb := R.b0
  have hB := Bdrop R hz hw hw1 hp hne
  have sum := main_terms R hw hw1.le hz1 he
  rw [DD_W R hz ⟨hw0,hw1.le⟩, DD_base R hp hw.ne' hne]
  rcases lt_or_gt_of_ne hp with hl|hr
  · have h0 : 0 ≤ z*(z-1-m p q)*((B p q z-B p q w)/(z-w)) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hz0.le (by linarith)) hB
    have hB0 := mul_nonneg hb (DD_atom_left R hz0 hl hw hw1)
    linarith only [sum,h0,hB0]
  have h1 : 0 ≤ b*((1/p-q*B p q w)/(z*w)) := by
    obtain ⟨hB0,hB1⟩ := R.Brange hw hw1.le
    have hqB : 0 ≤ 1/p-q*B p q w := by
      nlinarith only [mul_nonneg hB0 (show 0 ≤ 1-q by linarith [R.qhi]), hB1]
    positivity
  have h2 := mul_nonneg_of_nonpos_of_nonpos (binder R hr.le hz1) hB
  rw [DD_atom R hz ⟨hw0,hw1.le⟩ hp hw.ne' hne]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [sum,h1,h2]


/-- Affine interpolation in the original ordinate y, extended by
    the tangent at w=p and by the limiting horizontal line at w=1. -/
def K (p q b t : ℝ) := 2*p*(1+m p q)/d p q-p+t*Z p q p+b/p
def slope (p q b t w : ℝ) := (1-p)*(-(1-w)+t*(1-w)*(w-2*m p q)
  + B p q w*w*(w-1-m p q) + b/w*(q*B p q w-(1-w)/p))
def A (p : ℝ) := p/(1-p)
def target (p q : ℝ) := A p*(1+m p q)/m p q
def line (p q b t w y : ℝ) := K p q b t+slope p q b t w*(y-A p)

private theorem V0 (R : Shape p q b) (t : ℝ) : V p q b t p = K p q b t := by
  have hh := W_form R (t := t) ⟨R.p0,R.phi.le⟩
  simp only [W,base,atom,sub_self,zero_mul,add_zero,R.x_eq,Real.one_rpow,one_mul] at hh
  apply mul_left_cancel₀ (ne_of_gt (sub_pos.mpr R.phi))
  rw [hh]
  unfold K
  ring

private theorem line_at (R : Shape p q b) (t w : ℝ) (hw : p < w) (hw1 : w < 1) :
    line p q b t w (A w) = V p q b t w := by
  have hp0 := R.p0
  have hp1 := sub_pos.mpr R.phi
  have hw0 := hp0.trans hw
  have hw1' := sub_pos.mpr hw1
  have hh := W_form R (t := t) ⟨hw0,hw1.le⟩
  unfold W at hh
  apply mul_left_cancel₀ hw1'.ne'
  rw [hh]
  unfold line K slope A base atom
  rw [Bform R ⟨hw0,hw1.le⟩]
  unfold Z
  field_simp [R.d0.ne']
  ring

def extra (p q w : ℝ) := Z p q p+p/m p q*(1-w)*(w-2*m p q)
def offset (p q w : ℝ) := m p q/2*(max 0 (extra p q w)/(1+max 0 (extra p q w)))
def choose (p q w : ℝ) := T p q w + offset p q w

private theorem coeff_target (R : Shape p q b) (w : ℝ) :
    extra p q w =
      (Z p q p + ((1-p)*(1-w)*(w-2*m p q))*(target p q-A p)) := by
  unfold extra target A
  field_simp [R.m0.ne',(sub_pos.mpr R.phi).ne']
  ring


private def targetB (p q w : ℝ) := 1/p+p/m p q*(q*B p q w-(1-w)/p)/w

private theorem targetB_pos (R : Shape p q b) {w : ℝ} (hw : p ≤ w) (h1 : w ≤ 1) :
    0 ≤ targetB p q w := by
  have hp := R.p0
  have hm := R.m0
  have hw0 := hp.trans_le hw
  rcases eq_or_lt_of_le h1 with rfl | h1
  · simp [targetB,B,hp.le]
  have ht : 0 ≤ (1-q)*w-p+p^2*q*B p q w := by
    rcases eq_or_lt_of_le hw with rfl | hw
    · rw [B,ite_eq_right R.phi.ne,ite_eq_left rfl]
      field_simp
      nlinarith only []
    have h := atom_tangent R ⟨hw0,h1⟩
    unfold atom at h
    rw [Bform R ⟨hw0,h1.le⟩] at h
    field_simp at h
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hw)
    nlinarith only [h]
  unfold targetB
  field_simp
  unfold m
  nlinarith only [ht]

private theorem target_eq (R : Shape p q b) {w : ℝ} (hw : p ≤ w) (e : ℝ) :
    line p q b (T p q w + e) w (target p q) =
       p*(1+m p q)/d p q*(2-(p-m p q)*T p q w)
          +b*targetB p q w+e*extra p q w := by
  have ha := sub_pos.mpr R.phi
  have hm := R.m0
  have hw0 := R.p0.trans_le hw
  have hw' := sub_pos.mpr (R.mp.trans_le hw)
  have hp := R.p0
  have hd := R.d0
  unfold line K slope target A targetB extra Z T
  field_simp
  unfold m d
  ring

private theorem extra_diag (R : Shape p q b) : 0 < extra p q p := by
  have h : extra p q p =
      p*(1-p)*(p-m p q)*(5*p-2-2*(1-q))/(m p q*d p q) := by
    unfold extra Z
    field_simp [R.m0.ne',R.d0.ne']
    unfold m d
    ring
  rw [h]
  have hp := R.p0
  have hp' := sub_pos.mpr R.phi
  have hm := R.m0
  have hmp := sub_pos.mpr R.mp
  have hd := R.d0
  have hc : 0 < 5*p-2-2*(1-q) := by linarith [R.plo]
  positivity


theorem offset_range (R : Shape p q b) (w : ℝ) :
    0 ≤ offset p q w ∧ offset p q w < m p q / 2 := by
  unfold offset
  have hm := R.m0
  have h0 := le_max_left 0 (extra p q w)
  constructor
  · positivity
  exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))

private theorem offset_extra (R : Shape p q b) (w : ℝ) :
    0 ≤ offset p q w*extra p q w := by
  rcases le_total 0 (extra p q w) with h|h
  · exact mul_nonneg (offset_range R w).1 h
  simp only [offset, max_eq_left h, zero_div,mul_zero,zero_mul,le_refl]

/-- The extrapolated value is positive even at both limiting nodes. -/
theorem at_target (R : Shape p q b) {w : ℝ} (hw : p ≤ w) (h1 : w ≤ 1) :
    0 < line p q b (choose p q w) w (target p q) := by
  rw [choose, target_eq R hw]
  have Hb := mul_nonneg R.b0 (targetB_pos R hw h1)
  have hp := R.p0
  have hm := R.m0
  have hd := R.d0
  rcases eq_or_lt_of_le hw with rfl|hw
  · have he := extra_diag R
    have ho : 0 < offset p q p := by unfold offset; rw [max_eq_right he.le]; positivity
    have hT : 2-(p-m p q)*T p q p = 0 := by
      unfold T B
      rw [ite_eq_right R.phi.ne, ite_eq_left rfl]
      field_simp [(sub_pos.mpr R.mp).ne']; ring
    rw [hT,mul_zero,zero_add]
    exact add_pos_of_nonneg_of_pos Hb (mul_pos ho he)
  have ht := sub_pos.mpr (Tprop R hw h1).2
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) Hb) (offset_extra R w)


def affine (p q b t w z : ℝ) := (1-z)*K p q b t+slope p q b t w*(z-p)/(1-p)

private theorem scaled_line (R : Shape p q b) {t w z : ℝ} (hz : z < 1) :
    affine p q b t w z = (1-z)*line p q b t w (A z) := by
  unfold affine line A
  field_simp [(sub_pos.mpr hz).ne',(sub_pos.mpr R.phi).ne']
  ring

private theorem gap (R : Shape p q b) {t w z : ℝ} (hw : p < w) (h1 : w < 1)
    (hzp : z ≠ p) (hzw : z ≠ w) :
    W p q b t z-affine p q b t w z = (z-p)*(z-w)*DD (W p q b t) z p w := by
  have hwv : W p q b t w = affine p q b t w w := by
    rw [scaled_line R h1, line_at R t w hw h1]; rfl
  have hpv : W p q b t p = affine p q b t w p := by
    simp [W,affine,V0 R]
  rw [DD, hwv, hpv]
  unfold affine
  field_simp [sub_ne_zero.mpr hzp,sub_ne_zero.mpr hzw,(sub_pos.mpr hw).ne',
    (sub_pos.mpr R.phi).ne']
  ring

/-- Strict lower bound for the interpolant error away from its nodes. -/
theorem sign_bound (R : Shape p q b) {w z : ℝ} (hw : p < w) (h1 : w < 1)
    (hz : z ∈ Ioc 0 1) (hp : z ≠ p) (hne : z ≠ w) :
    m p q/2 < (W p q b (choose p q w) z - affine p q b (choose p q w) w z)/
       ((z-p)*(z-w)) := by
  rw [gap R hw h1 hp hne, mul_div_cancel_left₀ _
    (mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hne))]
  obtain ⟨ho,ho'⟩ := offset_range R w
  have H := interpolation R hw h1 hz hp hne ho
  unfold choose
  linarith only [H,ho']

theorem slope_neg (R : Shape p q b) {w : ℝ} (hw : p < w) (h1 : w < 1) :
    slope p q b (choose p q w) w < 0 := by
  have hi := sign_bound R hw h1 (show (1:ℝ) ∈ Ioc 0 1 by norm_num) R.phi.ne' h1.ne'
  have hp0 := sub_pos.mpr R.phi
  have hw0 := sub_pos.mpr h1
  have hm := R.m0
  have hv := (div_pos_iff_of_pos_right (mul_pos hp0 hw0)).mp
    ((show 0 < m p q/2 by positivity).trans hi)
  simpa [W,affine,hp0.ne'] using hv


private theorem bound_T (R : Shape p q b) {w : ℝ} (hw : p < w) (h1 : w ≤ 1) :
    w-p ≤ 2-(p-m p q)*T p q w := by
  have hp := R.p0
  have hm := R.m0
  have hwp := R.mp
  have hB := (R.Brange hw h1).2
  have hw0 := hp.trans hw
  have hs : 0 < w-m p q := by linarith
  unfold T
  calc
    _ ≤ (w-p)*(1+m p q/p)/(w-m p q) := by
      rw [le_div_iff₀ hs]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hw.le)
      linarith [div_pos hm hp]
    _ = 2-(p-m p q)*((1+w*(1/p))/(w-m p q)) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- Extrapolation margin independent of the second node, valid on
    the whole open p interval. -/
def margin (p q : ℝ) := m p q*(extra p q p)^2/(4*(2+extra p q p))

theorem margin_pos (R : Shape p q b) : 0 < margin p q := by
  unfold margin
  have := R.m0
  have := extra_diag R
  positivity

private theorem shortbound {v t m : ℝ} (hm : 0 < m) (ht : 0 < t) (hv : t/2 ≤ v) :
    m*t^2/(4*(2+t)) ≤ m/2*(max 0 v/(1+max 0 v))*v := by
  have hv0 : 0 < v := by linarith
  rw [max_eq_right hv0.le]
  calc
    _ = m/2 * (t/(2+t)) * (t/2) := by field_simp; ring
    _ ≤ _ := by
      have h : t/(2+t) ≤ v/(1+v) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        (by nlinarith only [hv])
      gcongr

theorem lower (R : Shape p q b) {w : ℝ} (hw : p < w) (h1 : w ≤ 1) :
    margin p q ≤ line p q b (choose p q w) w (target p q) := by
  rw [choose,target_eq R hw.le]
  have hb := mul_nonneg R.b0 (targetB_pos R hw.le h1)
  have hd := R.d0
  have hp := R.p0
  have hm := R.m0
  have hgap := bound_T R hw h1
  have ht := extra_diag R
  have hl : p*(w-p)/2 ≤ p*(1+m p q)/d p q*(2-(p-m p q)*T p q w) := by
    have h : p/2 ≤ p*(1+m p q)/d p q := by
      apply (le_div_iff₀ hd).mpr
      have h' : d p q ≤ 2 := by unfold d; linarith [R.phi,R.qlo]
      nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr h'),mul_pos hp hm]
    rw [mul_div_right_comm]
    exact mul_le_mul h hgap (sub_nonneg.mpr hw.le) (by positivity)
  rcases le_total (m p q * extra p q p / 2) (p*(w-p)) with hd | hd
  · have h : margin p q ≤ m p q*extra p q p/4 := by
      unfold margin
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_pos hm ht]
    linarith only [h,hl,hd,hb,offset_extra R w]
  have hdiff : (extra p q w-extra p q p)*m p q =
      p*(w-p)*(1+2*m p q-w-p) := by
    unfold extra; field_simp; ring
  have hw' : 0 ≤ p*(w-p) := mul_nonneg hp.le (sub_nonneg.mpr hw.le)
  have hs : extra p q p/2 ≤ extra p q w := by
    apply le_of_mul_le_mul_right _ hm
    nlinarith only [hdiff,hd,mul_nonneg hw' (show 0 ≤ 2+2*m p q-w-p by linarith [R.phi])]
  have hmrg : margin p q ≤ offset p q w * extra p q w := shortbound hm ht hs
  linarith only [hw',hl,hb,hmrg]


theorem upper (R : Shape p q b) {w : ℝ} (hw : p < w) (h1 : w < 1) :
    -slope p q b (choose p q w) w < 8*(1+b) := by
  have hp := R.p0
  have hp1 := R.phi
  have hp' : 1/2 < p := by linarith [R.qhi,R.plo]
  have hw0 := hp.trans hw
  have hwm : 0 < w-2*m p q := by unfold m; linarith [R.plo]
  have hm := R.m0
  have hb := R.b0
  obtain ⟨hg,hg'⟩ := R.Brange hw h1.le
  have hg2 : B p q w ≤ 2 := hg'.le.trans ((div_le_iff₀ hp).2 (by linarith))
  have ht : 0 ≤ choose p q w := by
    unfold choose
    linarith [(Tprop R hw h1.le).1,(offset_range R w).1]
  have ht' : 0 ≤ choose p q w*(1-w)*(w-2*m p q) := by positivity
  have hf : 0 ≤ 1+m p q-w := by linarith
  have hf' : 1+m p q-w ≤ 1 := by linarith [R.mp]
  have hg3 : B p q w*w*(1+m p q-w) ≤ 2 := by
    calc
      B p q w*w*(1+m p q-w) ≤ (2:ℝ)*1*1 := by gcongr
      _ = _ := by norm_num
  have hs0 : 0 ≤ b/w := by positivity
  have hs : b/w ≤ 2*b := (div_le_iff₀ hw0).2 (by
    nlinarith only [mul_nonneg hb (show 0 ≤ 2*w-1 by linarith)])
  have hrat : (1-w)/p ≤ 2 := (div_le_iff₀ hp).2 (by linarith)
  have hf2 : (1-w)/p-q*B p q w ≤ 4 := by
    nlinarith only [mul_nonneg (show 0 ≤ q+1 by linarith [R.qlo]) hg,hg2,hrat]
  have hpiece := (mul_le_mul_of_nonneg_left hf2 hs0).trans
    (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 4))
  have inner : (1-w)-choose p q w*(1-w)*(w-2*m p q)
      + B p q w*w*(1+m p q-w)+b/w*((1-w)/p-q*B p q w) ≤ 3+8*b := by
    linarith only [hpiece,hg3,ht',hw0]
  have tot := mul_le_mul_of_nonneg_left inner (sub_nonneg.mpr hp1.le)
  unfold slope
  nlinarith only [tot,mul_nonneg hp.le (show 0 ≤ 3+8*b by positivity)]


theorem point (R : Shape p q b) {w z v : ℝ} (hw : p < w) (h1 : w < 1)
    (hz : z ∈ Ioo 0 1) (hn : v*((z-p)*(z-w)) < 0) :
    0 < v*(line p q b (choose p q w) w (A z)-V p q b (choose p q w) z) := by
  have hn1 : z ≠ p := by rintro rfl; simp at hn
  have hn2 : z ≠ w := by rintro rfl; simp at hn
  let t := choose p q w
  have hm := R.m0
  obtain ⟨ho,ho'⟩ := offset_range R w
  have dd : 0 < DD (W p q b t) z p w := by
    have hd := interpolation R hw h1 ⟨hz.1,hz.2.le⟩ hn1 hn2 ho
    change _ < DD (W p q b t) z p w at hd
    linarith only [hm,ho',hd]
  have hh := gap R (t := t) hw h1 hn1 hn2
  rw [scaled_line R hz.2, W] at hh
  change 0 < v*(line p q b t w (A z)-V p q b t z)
  apply pos_of_mul_pos_right _ (sub_pos.mpr hz.2).le
  calc
    _ = -v*((1-z)*V p q b t z - (1-z)*line p q b t w (A z)) := by ring
    _ = -(v*((z-p)*(z-w)))*DD (W p q b t) z p w := by rw [hh]; ring
    _ > 0 := mul_pos (neg_pos.mpr hn) dd


open MeasureTheory

/-- The density v is relative to a nonzero positive measure. The two
annihilators use the normalization P / chi(p) of the displayed text. -/
structure Moments (p q b w : ℝ) (ν : Measure ℝ) (v : ℝ → ℝ) : Prop where
  ne : ν ≠ 0
  where_pos : ∀ᵐ z ∂ν, z ∈ Ioo 0 1 ∧ v z*((z-p)*(z-w)) < 0
  mass : Integrable v ν
  first : Integrable (fun z => v z*(A z-target p q)) ν
  pmom : Integrable (fun z => v z*P p q b z) ν
  zmom : Integrable (fun z => v z*Z p q z) ν
  pzero : (∫ z, v z*P p q b z ∂ν) = 0
  zzero : (∫ z, v z*Z p q z ∂ν) = 0

theorem signed_moment (R : Shape p q b) {w : ℝ} (hw : p < w) (h1 : w < 1)
    {ν : Measure ℝ} {v : ℝ → ℝ} (H : Moments p q b w ν v) :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ margin p q ≤ a₁ ∧ a₂ < 8*(1+b) ∧
      0 < a₁*(∫ z, v z ∂ν) - a₂*(∫ z, v z*(A z-target p q) ∂ν) := by
  let t := choose p q w
  let a₁ := line p q b t w (target p q)
  let a₂ := -slope p q b t w
  refine ⟨a₁, a₂, (margin_pos R).trans_le (lower R hw h1.le),
    neg_pos.mpr (slope_neg R hw h1), lower R hw h1.le, upper R hw h1, ?_⟩
  let f (z : ℝ) := a₁*v z-a₂*(v z*(A z-target p q))+(1/q)*(v z*P p q b z)
       +(1/q-t)*(v z*Z p q z)
  have hm := H.mass.const_mul a₁
  have hy := H.first.const_mul a₂
  have hp := H.pmom.const_mul (1/q)
  have hz := H.zmom.const_mul (1/q-t)
  have hfi : Integrable f ν := ((hm.sub hy).add hp).add hz
  have he : ∀ᵐ z ∂ν, 0 < f z := by
    filter_upwards [H.where_pos] with z hh
    have h := point R hw h1 hh.1 hh.2
    have hx : f z = v z*(line p q b t w (A z)-V p q b t z) := by
      unfold f a₁ a₂ line V
      ring
    rw [hx]
    exact h
  have hnn : 0 ≤ᵐ[ν] f := he.mono (fun _ h => h.le)
  have hpos : 0 < ∫ z, f z ∂ν := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
    intro h
    have heq := (integral_eq_zero_iff_of_nonneg_ae hnn hfi).mp h.symm
    have : (ae ν).NeBot := ae_neBot.mpr H.ne
    obtain ⟨z,hz,he⟩ := (he.and heq).exists
    exact hz.ne' he
  have hv : (∫ z, f z ∂ν) =
      a₁*(∫ z, v z ∂ν) - a₂*(∫ z, v z*(A z-target p q) ∂ν) := by
    unfold f
    have hxy : Integrable (fun x => a₁*v x - a₂*(v x*(A x-target p q))) ν := hm.sub hy
    have hxp : Integrable (fun x => a₁*v x - a₂*(v x*(A x-target p q))
         +(1/q)*(v x*P p q b x)) ν := hxy.add hp
    rw [integral_add hxp hz,integral_add hxy hp,integral_sub hm hy]
    simp only [integral_const_mul,H.pzero,H.zzero,mul_zero,add_zero]
  rwa [hv] at hpos

end ChamberSecant

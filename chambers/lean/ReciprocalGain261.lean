import DuetTilt261
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Rectangular quadratic fields in reciprocal projective coordinates.
An exponential Lyapunov function on a half-plane extends continuously
to infinity, taking the same value at all its oblique saddles. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart.Gain

def Z (p : Space) := p.2/p.1.2
def X (f : Coeff) (p : Space) := p.1.1/p.1.2+f 6*Z p^2
def T (f : Coeff) (z : ℝ) := -(2*f 3+1)*f 6*z^2 + f 1*z+f 4
def R (f : Coeff) (z : ℝ) := f 3*(f 6)^2*z^4-f 1*f 6*z^3+(f 0-f 4*f 6)*z^2+f 2*z+f 5

variable {f : Coeff} {z : ℝ → Space} {t : ℝ} {p : Space}

theorem rate_Z (hf : Rect f) (hz : Trajectory f z) (hy : (z t).1.2 ≠ 0) :
    HasDerivAt (Z ∘ z) (-(z t).1.2*X f (z t)*Z (z t)) t := by
  have ha := hz.ode t
  apply ((Lyap.Wrate ha).div (Lyap.Yrate ha) hy).congr_deriv
  obtain ⟨a,b,c,d,e⟩ := hf
  simp only [X,Z,compact,hom,a,b,c,d,e]
  field_simp; ring

theorem rate_X (hf : Rect f) (hz : Trajectory f z) (hy : (z t).1.2 ≠ 0) :
    HasDerivAt (X f ∘ z)
      ((z t).1.2*((f 3-1)*X f (z t)^2 + T f (Z (z t))*X f (z t)+R f (Z (z t)))) t := by
  have ha := hz.ode t
  have hb := rate_Z hf hz hy
  apply (((Lyap.Xrate ha).div (Lyap.Yrate ha) hy).add ((hb.pow 2).const_mul (f 6))).congr_deriv
  obtain ⟨a,b,c,d,e⟩ := hf
  simp only [X,Z,T,R,compact,hom,Function.comp_apply,a,b,c,d,e,Nat.cast_ofNat,Nat.reduceSub]
  field_simp; ring

def m (f : Coeff) := (f 3-1)/2
def H (f : Coeff) (z : ℝ) := (z^2)^m f
def W (f : Coeff) (p : Space) := H f (Z p)*X f p

theorem rate_H (hf : Rect f) (hz : Trajectory f z) (hy : (z t).1.2 ≠ 0) (hw : (z t).2 ≠ 0) :
    HasDerivAt (H f ∘ Z ∘ z) (-(z t).1.2*X f (z t)*(f 3-1)*H f (Z (z t))) t := by
  have hn : Z (z t) ≠ 0 := div_ne_zero hw hy
  have hr := rate_Z hf hz hy
  apply ((Real.hasDerivAt_rpow_const (p:=m f) (.inl (pow_ne_zero 2 hn))).comp t (hr.pow 2)).congr_deriv
  simp only [Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub]
  rw [Real.rpow_sub_one (pow_ne_zero _ hn)]
  unfold H m; field_simp

theorem rate_W (hf : Rect f) (hz : Trajectory f z) (hy : (z t).1.2 ≠ 0) (hw : (z t).2 ≠ 0) :
    HasDerivAt (W f ∘ z)
      ((z t).1.2*(T f (Z (z t))*W f (z t)+H f (Z (z t))*R f (Z (z t)))) t := by
  apply ((rate_H hf hz hy hw).mul (rate_X hf hz hy)).congr_deriv
  simp only [Function.comp_apply,W]; ring

def r (f : Coeff) (k : ℕ) := 2*(f 3-1)+(k:ℝ)
def piece (f : Coeff) (k : ℕ) (x : ℝ) := -(H f x)^2*x^k/r f k

theorem rate_piece (k : ℕ) (hf : Rect f) (hk : 1 < f 3)
    (hz : Trajectory f z) (hy : (z t).1.2 ≠ 0) (hw : (z t).2 ≠ 0) :
    HasDerivAt (piece f k ∘ Z ∘ z)
      ((z t).1.2*W f (z t)*H f (Z (z t))*Z (z t)^k) t := by
  have hn : r f k ≠ 0 := by unfold r;positivity
  have he := (rate_H hf hz hy hw).pow 2
  have ht := (rate_Z hf hz hy).pow k
  apply ((he.neg.mul ht).div_const (r f k)).congr_deriv
  simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Nat.cast_ofNat,Nat.reduceSub,W]
  apply (div_eq_iff hn).mpr
  unfold r
  cases k with
  | zero => simp; ring
  | succ k => simp only [Nat.succ_sub_one,pow_succ];ring

def V (f : Coeff) (x : ℝ) :=
    f 3*(f 6)^2*piece f 4 x-f 1*f 6*piece f 3 x+
      (f 0-f 4*f 6)*piece f 2 x+f 2*piece f 1 x+f 5*piece f 0 x

theorem rate_V (hf : Rect f) (hk : 1 < f 3)
    (hz : Trajectory f z) (hy : (z t).1.2 ≠ 0) (hw : (z t).2 ≠ 0) :
    HasDerivAt (V f ∘ Z ∘ z)
      ((z t).1.2*W f (z t)*H f (Z (z t))*R f (Z (z t))) t := by
  have d (k : ℕ) (a : ℝ) := (rate_piece k hf hk hz hy hw).const_mul a
  apply (((((d 4 (f 3*(f 6)^2)).sub (d 3 (f 1*f 6))).add
    (d 2 (f 0-f 4*f 6))).add (d 1 (f 2))).add (d 0 (f 5))).congr_deriv
  unfold R;ring

def E (f : Coeff) (c : ℝ) (p : Space) := c*W f p+c^2*V f (Z p)
def gain (f : Coeff) (c : ℝ) (p : Space) := (c*W f p-1)*Real.exp (E f c p)
def test (f : Coeff) (c x : ℝ) := T f x + c*H f x*R f x

theorem rate (c : ℝ) (hf : Rect f) (hk : 1 < f 3)
    (hz : Trajectory f z) (hy : (z t).1.2 ≠ 0) (hw : (z t).2 ≠ 0) :
    HasDerivAt (gain f c ∘ z)
      ((z t).1.2*c^2 * Real.exp (E f c (z t)) * test f c (Z (z t)) * (W f (z t))^2) t := by
  have h := (rate_W hf hz hy hw).const_mul c
  have he := (rate_V hf hk hz hy hw).const_mul (c^2)
  apply ((h.sub_const 1).mul (h.add he).exp).congr_deriv
  simp only [Function.comp_apply,Pi.add_apply,test,E];ring

theorem cont (c : ℝ) (hk : 1 < f 3) (hy : p.1.2 ≠ 0) : ContinuousAt (gain f c) p := by
  have hm : 0 ≤ m f := by unfold m;linarith
  have hh : Continuous (H f) := (Real.continuous_rpow_const hm).comp (continuous_id.pow 2)
  have hc (k : ℕ) : Continuous (piece f k) := ((hh.pow 2).neg.mul (continuous_id.pow k)).div_const _
  have hv : Continuous (V f) := by unfold V;fun_prop
  have hZ : ContinuousAt Z p := continuousAt_snd.div continuousAt_fst.snd hy
  have hX : ContinuousAt (X f) p := (continuousAt_fst.fst.div continuousAt_fst.snd hy).add
    (continuousAt_const.mul (hZ.pow 2))
  have hW : ContinuousAt (W f) p := (hh.continuousAt.comp hZ).mul hX
  unfold gain E
  fun_prop

theorem equator (c : ℝ) (hk : 1 < f 3) (hw : p.2 = 0) : gain f c p = -1 := by
  have hm : 0 < m f := by unfold m;linarith
  simp [gain,E,W,V,piece,H,Z,hw,Real.zero_rpow hm.ne']

end Chambers.Chart.Gain

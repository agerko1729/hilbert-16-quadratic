import HighWall261
import ReciprocalScale261

/-! Logarithmic energy on the lower side of the auxiliary line.
A one-dimensional integral cancels the mixed velocity term. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair.Data
variable (a : Data) {z : ℝ → Space} {s : ℝ}

def x (p : Space) := -Gain.Z p
def weight (t : ℝ) := Gain.H a.F t
def cut (t : ℝ) := (t+a.rad)*(t+a.A)
def base (t : ℝ) := a.weight t*a.cut t
def height (p : Space) := a.base (x p)-Gain.W a.F p
def force (t : ℝ) := a.k*(t-a.B)*a.S t/(t+a.rad)
def defect (t : ℝ) := a.slack-a.k*a.h*(t-a.B)/(t+a.rad)

theorem even (p : Space) : a.weight (x p) = Gain.H a.F (Gain.Z p) := by simp [weight,x,Gain.H]
theorem xpos {p : Space} (hy : p.1.2 < 0) (hw : 0 < p.2) : 0 < x p :=
  neg_pos.mpr (div_neg_of_pos_of_neg hw hy)
theorem weight_pos {t : ℝ} (ht : 0 < t) : 0 < a.weight t :=
  Real.rpow_pos_of_pos (sq_pos_of_pos ht) _
theorem base_pos (h : a.Good) (hw : a.Wall) {t : ℝ} (ht : 0 < t) : 0 < a.base t :=
  mul_pos (a.weight_pos ht) (mul_pos (add_pos ht hw.pos) (add_pos ht h.A))
theorem height_pos {p : Space} (hy : p.1.2 < 0) (hw : 0 < p.2) (hs : a.face p < 0) :
    0 < a.height p := by
  have he : a.height p*p.1.2 = a.weight (x p)*a.face p := by
    unfold height base cut Gain.W;rw [←even]
    unfold x Gain.X Gain.Z face Wheel.side
    rw [id6]
    have := hy.ne;field_simp;ring
  exact pos_of_mul_neg_left (he.symm ▸ mul_neg_of_pos_of_neg (a.weight_pos (xpos hy hw)) hs) hy.le

theorem base_increasing (h : a.Good) (hw : a.Wall) {r t : ℝ} (hr : 0 < r) (ht : r < t) :
    a.base r < a.base t := by
  have hm : 0 ≤ Gain.m a.F := by unfold Gain.m;rw [id3];linarith only [h.k]
  have hh : a.weight r ≤ a.weight t :=
    Real.rpow_le_rpow (sq_nonneg r) (pow_le_pow_left₀ hr.le ht.le 2) hm
  have h₁ : 0 < a.cut r := mul_pos (add_pos hr hw.pos) (add_pos hr h.A)
  have h₂ : a.cut r < a.cut t := by
    unfold cut
    linarith only [mul_pos (sub_pos.mpr ht) (add_pos (add_pos (add_pos hr (hr.trans ht)) hw.pos) h.A)]
  exact (mul_le_mul_of_nonneg_right hh h₁.le).trans_lt (mul_lt_mul_of_pos_left h₂ (a.weight_pos (hr.trans ht)))

theorem defect_pos (h : a.Good) (hw : a.Wall) {t : ℝ} (ht : 0 < t) : 0 < a.defect t := by
  apply sub_pos.mpr
  apply lt_trans _ hw.gap
  apply (div_lt_iff₀ (add_pos ht hw.pos)).mpr
  exact mul_lt_mul_of_pos_left (by linarith only [h.B,hw.pos]) (mul_pos (zero_lt_one.trans h.k) h.h)

theorem shift_rate (hz : Trajectory a.F z) (hy : (z s).1.2 < 0) :
    HasDerivAt (x ∘ z) (-(z s).1.2*Gain.X a.F (z s)*x (z s)) s := by
  apply (Gain.rate_Z a.rectangular hz hy.ne).neg.congr_deriv
  unfold x;ring

theorem law (t : ℝ) (hn : t+a.rad ≠ 0) :
    Gain.R a.F (-t) = a.force t*a.cut t ∧
    (a.k-1)*a.cut t + t*(2*t+a.rad+a.A)+Gain.T a.F (-t) = -(a.force t+a.defect t) := by
  have he := Gain.reciprocal (f:=a.F) (-t)
  simp only [id6,one_pow,one_mul,neg_one_mul,neg_neg,a.poly] at he
  constructor
  · rw [he]
    unfold force cut; field_simp
  unfold force defect cut
  field_simp
  simp [Gain.T,F,rect,Q,slack,S,rad];ring

theorem height_rate (_h : a.Good) (hw : a.Wall)
    (hz : Trajectory a.F z) (hy : (z s).1.2 < 0) (hu : 0 < (z s).2) :
    HasDerivAt (a.height ∘ z) (-(z s).1.2*(a.force (x (z s))*a.height (z s)+
      a.defect (x (z s))*(a.height (z s)-a.base (x (z s))))) s := by
  have hX := a.shift_rate hz hy
  have hc := (hX.add_const a.rad).mul (hX.add_const a.A)
  have he := Gain.rate_H a.rectangular hz hy.ne hu.ne'
  have hH : HasDerivAt (a.weight ∘ x ∘ z)
      (-(z s).1.2*Gain.X a.F (z s)*(a.k-1)*a.weight (x (z s))) s := by
    rw [show a.weight ∘ x ∘ z = Gain.H a.F ∘ Gain.Z ∘ z from funext (fun t => a.even _),even]
    exact he
  have ho := Gain.rate_W a.rectangular hz hy.ne hu.ne'
  obtain ⟨hr,ht⟩ := a.law (x (z s)) (add_pos (xpos hy hu) hw.pos).ne'
  rw [show -x (z s) = Gain.Z (z s) by simp [x]] at hr ht
  apply ((hH.mul hc).sub ho).congr_deriv
  simp only [Function.comp_apply,Pi.mul_apply,height,base,Gain.W,←even,hr]
  unfold cut at ht ⊢
  linear_combination -(z s).1.2*Gain.X a.F (z s)*a.weight (x (z s))*ht

def rhs (t : ℝ) := a.weight t*(a.force t+a.defect t*(1-a.base a.B/a.base t))
def primitive (v : ℝ) := ∫ t in (0:ℝ)..v, a.rhs (Real.exp t)

theorem primitive_rate (h : a.Good) (hw : a.Wall) (t : ℝ) :
    HasDerivAt a.primitive (a.rhs (Real.exp t)) t := by
  have hc : Continuous (fun t => a.rhs (Real.exp t)) := by
    have h₁ : Continuous a.weight := Gain.continuous_H h.k
    have h₂ : Continuous a.base := h₁.mul (by unfold cut;fun_prop)
    have h₃ : ∀ x, a.base (Real.exp x) ≠ 0 := fun x => (a.base_pos h hw (Real.exp_pos x)).ne'
    have h₄ : ∀ x, Real.exp x+a.rad ≠ 0 := fun x => (add_pos (Real.exp_pos x) hw.pos).ne'
    unfold rhs force defect S
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

end Chambers.Chart.Pair.Data

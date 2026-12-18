import AscendDuetScale261

/-! When the negative wing is long, divide the restoring force
    by both damping-root factors.  The quotient strictly decreases
    in the reflected ordinate, also beyond the profile root. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv)
variable {p : Params} {x : ℝ} {b : FourCycles.Positive.Profile}
    (w : LargerSide p) (h : FourCycles.Positive.Represents p b)

def splitRatio (b : FourCycles.Positive.Profile) (x : ℝ) :=
  (b.S-x)/(x-1)*((b.ρ+x)/(b.A+x))

theorem split_falls (hx : 1<x) (hd : b.d≤0) (hs : 1<b.S) :
    ∃D,HasDerivAt (splitRatio b) D x ∧ D<0 := by
  have hA := b.A_pos
  have hr := b.ρ_pos
  have hu : 0<x-1 := sub_pos.mpr hx
  have hv : 0<b.A+x := by linarith
  have hf := (hasDerivAt_id x).const_sub b.S
  have hg := (hasDerivAt_id x).sub_const 1
  have hh := (hasDerivAt_id x).const_add b.ρ
  have hi := (hasDerivAt_id x).const_add b.A
  rcases le_total b.S x with he|he
  · have h₁ : HasDerivAt (fun y => (b.S-y)/(y-1)) ((1-b.S)/(x-1)^2) x :=
      (hf.div hg hu.ne').congr_deriv (by simp)
    have h₂ : HasDerivAt (fun y => (b.ρ+y)/(b.A+y)) ((b.A-b.ρ)/(b.A+x)^2) x :=
      (hh.div hi hv.ne').congr_deriv (by simp)
    refine ⟨_,h₁.mul h₂,add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (sub_neg.mpr hs) (sq_pos_of_pos hu)) (by positivity)) ?_⟩
    have ht : b.ρ≤b.A := sub_nonpos.mp hd
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hu.le)
      (div_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))
  have eq : splitRatio b=fun y => (b.S-y)/(b.A+y)*((b.ρ+y)/(y-1)) := by funext y;unfold splitRatio;ring
  rw [eq]
  have h₁ : HasDerivAt (fun y => (b.S-y)/(b.A+y)) (-(b.A+b.S)/(b.A+x)^2) x :=
    (hf.div hi hv.ne').congr_deriv (by simp;ring)
  have h₂ : HasDerivAt (fun y => (b.ρ+y)/(y-1)) (-(1+b.ρ)/(x-1)^2) x :=
    (hh.div hg hu.ne').congr_deriv (by simp;ring)
  refine ⟨_,h₁.mul h₂,add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hv)) (by positivity)) ?_⟩
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr he) hv.le)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

def baseRatio (p : Params) (x : ℝ) :=
  p.q*(1+p.q)-p.k*(p.A-1)*(1+p.q)/x+p.k*p.q*p.A/x^2

include w in
theorem rises (ha : 1+p.q<p.A*p.k) (hx : 1<x) :
    ∃D,HasDerivAt (baseRatio p) D x ∧ 0<D := by
  have hq := w.left
  have hk : 0<p.k := sub_pos.mpr w.right
  have hA := w.pos
  have hh : 0<x := zero_lt_one.trans hx
  have hu : 2*p.q*p.A<(p.A-1)*(1+p.q) := by unfold Params.k at ha;linarith only [ha]
  have hg := lt_mul_of_one_lt_right ((by positivity : 0<2*p.q*p.A).trans hu) hx
  refine ⟨p.k*((p.A-1)*(1+p.q)*x-2*p.q*p.A)/x^3,?_,div_pos (mul_pos hk (sub_pos.mpr (hu.trans hg))) (by positivity)⟩
  have h₁ := (hasDerivAt_const x (p.k*(p.A-1)*(1+p.q))).div (hasDerivAt_id x) hh.ne'
  have h₂ := (hasDerivAt_const x (p.k*p.q*p.A)).div ((hasDerivAt_id x).pow 2) (pow_ne_zero _ hh.ne')
  apply ((h₁.const_sub (p.q*(1+p.q))).add h₂).congr_deriv
  simp;field_simp;ring

def forceRatio (p : Params) (x : ℝ) := p.R (-x)/((x-1)*(p.A+x))

include w h in
theorem negative_ratio (ha : 1+p.q<p.A*p.k) (hd : b.d≤0) (hs : 1<b.S) (hx : 1<x) :
    ∃D,HasDerivAt (forceRatio p) D x ∧ D<0 := by
  have hq := w.left
  have hk : 0<p.k := sub_pos.mpr w.right
  have hA := w.pos
  let den := p.k*(1+2*p.q)^2
  have hv : 0<den := by unfold den;positivity
  obtain ⟨D,hD,h₁⟩ := split_falls hx hd hs
  obtain ⟨E,hE,h₂⟩ := rises w ha hx
  have ht := (hD.const_mul b.u).sub (hE.div_const den)
  refine ⟨_,ht.congr_of_eventuallyEq ?_,sub_neg.mpr ((mul_neg_of_pos_of_neg b.u_pos h₁).trans (div_pos h₂ hv))⟩
  filter_upwards [Ioi_mem_nhds hx] with y hy
  change 1<y at hy
  have h₁ : 0<y := zero_lt_one.trans hy
  have h₂ : 0<y-1 := sub_pos.mpr hy
  have h₃ : 0<1-p.q := hk
  change forceRatio p y=b.u*splitRatio b y-baseRatio p y/den
  unfold forceRatio splitRatio baseRatio den
  rw [decomposition w.hp (neg_ne_zero.mpr h₁.ne'),h.correction_eq,h.A]
  unfold N Params.k
  field_simp;ring

end Chambers.Ascend.Duets

import TrineFloor261

/-! Reciprocal coordinates in the sector with one source.
A scalar crossing test is quadratic in the reciprocal ordinate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable (w : Data)
def y (q : Space) := -q.1.2
def Z (q : Space) := -Gain.Z q
def X (q : Space) := -(q.1.1/q.1.2+(Z q)^2)
def R (v : ℝ) := w.k*(v-w.v)*(v+w.A)*(v+w.B)*(v+w.C)
def S (v : ℝ) := (v+w.B)*(v+w.C)
def W (q : Space) := X q / w.S (Z q)
def α (v : ℝ) := (w.k-1)*w.S v+v*(2*v+w.B+w.C)
def g (v : ℝ) := w.k*(v-w.v)*(v+w.A)
def cut (j v : ℝ) := (j-1)*((w.k+1)*j-w.k)*v^2+w.k*(1-j)*(w.A-w.v-j*(w.B+w.C))*v+
  (w.k-1)*j^2*w.B*w.C+j*w.m-w.k*w.A*w.v

theorem eval (j v : ℝ) : w.α v*j^2-w.U₂ v*j+w.g v = w.cut j v := by
  unfold α S U₂ g cut m N;ring

theorem X_id (q : Space) : X q = -Gain.X w.f q := by
  have hv : w.f 6=1 := w.param 1
  simp [X,Z,Gain.X,hv]

variable {q : Space}
theorem cZ' (hy : y q ≠ 0) : ContinuousAt Z q := (cZ (neg_ne_zero.mp hy)).neg
theorem cX' (hy : y q ≠ 0) : ContinuousAt X q :=
  ((continuousAt_fst.fst.div continuousAt_fst.snd (neg_ne_zero.mp hy)).add ((cZ' hy).pow 2)).neg

namespace Good
variable {w} (h : w.Good) {M : Set Space} {z : ℝ → Space} {t j v : ℝ}
include h

theorem s_pos (hv : 0 ≤ v) : 0 < w.S v :=
  mul_pos (add_pos_of_nonneg_of_pos hv h.posB) (add_pos_of_nonneg_of_pos hv h.hC)
theorem α_pos (hv : 0 ≤ v) : 0 < w.α v :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h.k) (h.s_pos hv))
    (mul_nonneg hv (by linarith only [h.posB,h.hC,hv]))
theorem cW (hy : y q ≠ 0) (hv : 0 ≤ Z q) : ContinuousAt w.W q :=
  (cX' hy).div (((cZ' hy).add continuousAt_const).mul ((cZ' hy).add continuousAt_const)) (h.s_pos hv).ne'

theorem lower (hc : Ribbon w.f w.r M) (hq : q ∈ M) : 0 < y q ∧ 0 ≤ Z q :=
  ⟨neg_pos.mpr (h.rot₂ hc hq),neg_nonneg.mpr
    (div_nonpos_of_nonneg_of_nonpos (hc.mem hq).2 (h.rot₂ hc hq).le)⟩

theorem dz (hz : HasDerivAt z (compact w.f (z t)) t) (hy : y (z t) ≠ 0) :
    HasDerivAt (Z ∘ z) (-y (z t)*X (z t)*Z (z t)) t := by
  apply (h.dZ hz (neg_ne_zero.mp hy)).neg.congr_deriv
  rw [w.X_id];unfold Z y;ring

theorem dx (hz : HasDerivAt z (compact w.f (z t)) t) (hy : y (z t) ≠ 0) :
    HasDerivAt (X ∘ z)
      (y (z t)*((w.k-1)*X (z t)^2+w.U₂ (Z (z t))*X (z t)+w.R (Z (z t)))) t := by
  have hn := neg_ne_zero.mp hy
  apply (((Lyap.Xrate hz).div (Lyap.Yrate hz) hn).add ((h.dz hz hy).pow 2)).neg.congr_deriv
  rw [show w.R (Z (z t))=Gain.R w.f (-Z (z t)) from (h.R₂ _).symm,
    show w.U₂ (Z (z t)) = -Gain.T w.f (-Z (z t)) by rw [h.T₂,neg_neg],←h.k_id]
  have hv : w.f 6=1 := w.param 1
  obtain ⟨a,b,c,d,e⟩ := h.chart.1
  simp only [Z,y,X,Gain.Z,Gain.R,Gain.T,compact,hom,comp_apply,Nat.reduceSub,Nat.cast_ofNat,hv,a,b,c,d,e]
  field_simp;ring

theorem dw (hz : HasDerivAt z (compact w.f (z t)) t) (hy : y (z t) ≠ 0) (hv : 0 ≤ Z (z t)) :
    HasDerivAt (w.W ∘ z)
      (y (z t)*(w.α (Z (z t))*w.W (z t)^2+w.U₂ (Z (z t))*w.W (z t)+w.g (Z (z t)))) t := by
  have hn := (h.s_pos hv).ne'
  have hr := h.dz hz hy
  have he : HasDerivAt (w.S ∘ Z ∘ z)
      (-(2*Z (z t)+w.B+w.C)*y (z t)*X (z t)*Z (z t)) t := by
    apply ((hr.add_const w.B).mul (hr.add_const w.C)).congr_deriv
    simp only [comp_apply];ring
  apply ((h.dx hz hy).div he hn).congr_deriv
  simp only [W,α,comp_apply]
  rw [show w.R (Z (z t)) = w.g (Z (z t))*w.S (Z (z t)) by unfold R g S;ring]
  field_simp;ring

theorem rightward (hc : Ribbon w.f w.r M) : ∃ q ∈ M, 0 < Z q ∧ 0 < w.W q := by
  obtain ⟨q,hq,v,hv,he⟩ := hc.ray (v:=(1,0)) (by simp)
  obtain ⟨hy,hw⟩ := h.lower hc hq
  have hh := congrArg Prod.snd he
  have hx := congrArg Prod.fst he
  simp [Sense.vector,w.mark] at hh hx
  have hu : Z q = w.v := by
    unfold Z Gain.Z;field_simp [neg_ne_zero.mp hy.ne']
    field_simp [h.v.ne'] at hh
    linarith only [hh]
  have hr : X q = v/y q := by
    unfold X y;rw [hu]
    field_simp [neg_ne_zero.mp hy.ne']
    field_simp [h.v.ne'] at hh
    linear_combination -hx-w.v*hh
  exact ⟨q,hq,hu.symm ▸ h.v,div_pos (hr.symm ▸ div_pos hv hy) (h.s_pos hw)⟩

theorem half (hc : Ribbon w.f w.r M) (hj : 0 < j) {i : ℝ} (hi : i ≠ 0)
    (ht : ∀ x ≥ (0:ℝ), 0 < i*w.cut j x) (hq : q ∈ M) : -j < w.W q := by
  have he : Ribbon.Sided M (fun q => w.W q+j) := by
    apply hc.test (fun q hq => (h.cW (h.lower hc hq).1.ne' (h.lower hc hq).2).add continuousAt_const) i hi
    intro z t hm hz hh
    obtain ⟨hy,hw⟩ := h.lower hc hm
    have hr := ((h.dw hz hy.ne' hw).add_const j).deriv
    have hw' : w.W (z t) = -j := eq_neg_of_add_eq_zero_left hh
    rw [hw',neg_sq,mul_neg,←sub_eq_add_neg,w.eval] at hr
    change 0 < i*deriv (fun s => (w.W ∘ z) s+j) t
    rw [hr,mul_left_comm]
    exact mul_pos hy (ht _ hw)
  rcases he with he|he
  · linarith only [he q hq]
  obtain ⟨v,hv,_,hh⟩ := h.rightward hc
  exact ((he v hv).not_gt (add_pos hh hj)).elim

theorem unit_cut (v : ℝ) : 0 < w.cut 1 v := by
  have hb : w.B*w.C < w.A^2 := by
    rw [pow_two]
    exact mul_lt_mul h.hA (h.hB.trans h.hA).le h.hC h.posA.le
  unfold cut m N
  linarith only [h.d,hb,mul_pos (mul_pos h.posK (sub_pos.mpr h.hA)) (sub_pos.mpr (h.hB.trans h.hA))]

theorem above (hc : Ribbon w.f w.r M) (hq : q ∈ M) : -w.S (Z q) < X q := by
  have he := h.half hc zero_lt_one one_ne_zero (fun x _ => by rw [one_mul]; exact h.unit_cut x) hq
  have ht := (lt_div_iff₀ (h.s_pos (h.lower hc hq).2)).mp he
  rwa [neg_one_mul] at ht

end Good
end Chambers.Trine.Data
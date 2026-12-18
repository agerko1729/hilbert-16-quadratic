import SkiesWestern261

/-! The angular constraint for a return at the central mark
prevents crossing the reciprocal ordinate of the finite saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable (w : Data)
def wheelQ (Z U : ℝ) := (w.C-w.k*(w.C-Z))*U^2+(w.C-Z)*((w.C-Z)*Z-w.U₁ Z)*U-
  (w.C-Z)*(w.k*(Z-w.A)*(Z-w.B)*(Z-w.C)*(Z+w.v))
def lineQ (Z : ℝ) := (w.C-Z)*(w.B-Z)
def railQ (q : Space) := Gain.X w.f q-w.lineQ (Gain.Z q)
def gateQ := w.U₁ w.C-w.C*(w.B-w.C)-w.k*(w.A-w.C)*(w.C+w.v)
theorem zenith : w.q=(-w.C,1/w.C) := by simp [q,row,FourRoots.Row.q,pt]

namespace Roots
variable {w} (h : w.Roots) {Z U : ℝ} {q : Space} {S : Set Space}
include h
theorem rotQ (hS : Ribbon w.f w.q S) (hq : q ∈ S) : 0 < q.1.2 := by
  have hf : w.f 6 ≠ 0 := (w.param 1).trans_ne one_ne_zero
  have hp := hS.side h.chart.1 hf (h.k_id.symm ▸ h.k) hq
  rw [w.zenith] at hp
  exact pos_of_mul_pos_right hp (one_div_pos.mpr h.hC).le

theorem turnQ (hS : Ribbon w.f w.q S) (hq : q ∈ S) :
    0 ≤ w.wheelQ (Gain.Z q) (Gain.X w.f q) := by
  have ht := hS.weak hq
  rw [h.sense,←Sense.wedge_speed hS.zero,w.zenith] at ht
  have hy := h.rotQ hS hq
  have hu := nonneg_of_mul_nonneg_right ht (one_div_pos.mpr h.hC)
  have he : q.1.2^3*w.wheelQ (Gain.Z q) (Gain.X w.f q) =
      w.C*wedge (Sense.vector (-w.C,1/w.C) q) (hom w.f q.1 q.2) := by
    unfold wheelQ
    rw [←h.R₁,←h.T₁,←h.k_id]
    have hv : w.f 6=1 := w.param 1
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.chart.1
    simp [wedge,Sense.vector,hom,Gain.X,Gain.Z,Gain.T,Gain.R,hv,h₁,h₂,h₃,h₄,h₅]
    field_simp [hy.ne',h.hC.ne'];ring
  exact nonneg_of_mul_nonneg_right (he.symm ▸ mul_nonneg h.hC.le hu) (pow_pos hy 3)

theorem shutQ (ht : tr w.f w.q^2<4*det w.f w.q) : w.gateQ<0 := by
  let a := w.C*(w.B-w.C)
  let b := w.k*(w.A-w.C)*(w.C+w.v)
  have ha : 0<a := mul_pos h.hC (sub_pos.mpr h.hB)
  have hb : 0<b := mul_pos (mul_pos h.posK (sub_pos.mpr (h.hB.trans h.hA))) (add_pos h.hC h.v)
  have hh : (w.U₁ w.C)^2<4*a*b := by
    rw [←h.tq]
    have he := h.dq
    unfold shapeQ at he;unfold a b
    linarith only [he,mul_lt_mul_of_pos_left ht (sq_pos_of_pos h.hC)]
  by_contra! hn
  change 0≤w.U₁ w.C-a-b at hn
  have he : a+b≤w.U₁ w.C := by linarith only [hn]
  linarith only [hh,pow_le_pow_left₀ (add_pos ha hb).le he 2,sq_nonneg (a-b)]

theorem rail_ne (hS : Ribbon w.f w.q S) (hq : q ∈ S) (hz : w.B<Gain.Z q) : w.railQ q≠0 := by
  intro he
  have ht := h.turnQ hS hq
  have hi (Z : ℝ) : w.wheelQ Z (w.lineQ Z)=(w.C-Z)^2*(Z-w.B)*w.gateQ := by
    unfold wheelQ lineQ gateQ U₁ N;ring
  rw [sub_eq_zero.mp he,hi] at ht
  exact (mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_neg (sub_neg.mpr (h.hB.trans hz)))
    (sub_pos.mpr hz)) (h.shutQ hS.focus)).not_ge ht

theorem stripQ (hS : Ribbon w.f w.q S) (hb : w.B<Z) (ha : Z<w.A)
    (ht : 0≤w.wheelQ Z U) (hl : U≤w.lineQ Z) : U<0 := by
  by_contra! hu
  have hc := sub_neg.mpr (h.hB.trans hb)
  have hh : 0<w.lineQ Z := mul_pos_of_neg_of_neg hc (sub_neg.mpr hb)
  let t := U/w.lineQ Z
  have ht₀ : 0≤t := div_nonneg hu hh.le
  have ht₁ : 0≤1-t := sub_nonneg.mpr ((div_le_one hh).mpr hl)
  have he : U=t*w.lineQ Z := (div_mul_cancel₀ _ hh.ne').symm
  let a := w.k*(Z-w.A)*(Z+w.v)
  let b := w.gateQ+(w.C-w.k*(w.C-Z))*(1-t)*(w.B-Z)
  have hp : a<0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.posK (sub_neg.mpr ha))
    (add_pos (h.posB.trans hb) h.v)
  have hq : b<0 := add_neg_of_neg_of_nonpos (h.shutQ hS.focus)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr ((mul_neg_of_pos_of_neg h.posK hc).le.trans h.hC.le)) ht₁)
      (sub_nonpos.mpr hb.le))
  have hf : (1-t)*a+t*b<0 := by
    rcases ht₀.eq_or_lt with ht₀|ht₀
    · simpa [←ht₀] using hp
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht₁ hp.le) (mul_neg_of_pos_of_neg ht₀ hq)
  have hv : w.wheelQ Z (t*w.lineQ Z)=(w.C-Z)^2*(Z-w.B)*((1-t)*a+t*b) := by
    unfold wheelQ lineQ a b gateQ U₁ N;ring
  rw [he,hv] at ht
  exact (mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_neg hc) (sub_pos.mpr hb)) hf).not_ge ht
end Roots
end Chambers.Trine.Data
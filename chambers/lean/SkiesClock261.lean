import SkiesSide261
import TrineEnergy261

/-! Both extreme sectors in the same signed reciprocal coordinate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable (w : Data) {q : Space}

def Zone (x : ℝ) := x < -w.B ∨ 0 < x

namespace Roots
variable {w} (h : w.Roots) {M : Set Space} {z : ℝ → Space} {t j v : ℝ}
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

theorem dw (hz : HasDerivAt z (compact w.f (z t)) t) (hy : y (z t) ≠ 0) (hn : w.S (Z (z t)) ≠ 0) :
    HasDerivAt (w.W ∘ z)
      (y (z t)*(w.α (Z (z t))*w.W (z t)^2+w.U₂ (Z (z t))*w.W (z t)+w.g (Z (z t)))) t := by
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


theorem factors (hv : w.Zone v) : 0 < w.S v ∧ 0 < w.α v ∧ v ≠ 0 := by
  rcases hv with hv|hv
  · have hu : v < 0 := hv.trans (neg_neg_of_pos h.posB)
    have hb : v+w.B < 0 := by linarith only [hv]
    have hc : v+w.C < 0 := by linarith only [hb,h.hB]
    have he : 0 < w.S v := mul_pos_of_neg_of_neg hb hc
    exact ⟨he,add_pos (mul_pos (sub_pos.mpr h.k) he)
      (mul_pos_of_neg_of_neg hu (by linarith only [hb,hc])),hu.ne⟩
  exact ⟨h.s_pos hv.le,h.α_pos hv.le,hv.ne'⟩

theorem leftward (hc : Ribbon w.f w.p M) : ∃ q ∈ M, Z q < -w.B ∧ 0 < w.W q := by
  obtain ⟨q,hq,v,hv,he⟩ := hc.ray (v:=(-1,0)) (by simp)
  have hy := h.rot₁ hc hq
  have hh := congrArg Prod.snd he
  have hx := congrArg Prod.fst he
  simp [Sense.vector,w.pole] at hh hx
  have hu : Z q = -w.A := by
    unfold Z Gain.Z;field_simp [hy.ne']
    field_simp [h.posA.ne'] at hh
    linarith only [hh]
  have hr : X q = v/q.1.2 := by
    unfold X;rw [hu]
    field_simp [hy.ne']
    field_simp [h.posA.ne'] at hh
    linear_combination -hx-w.A*hh
  have hb := hu.trans_lt (neg_lt_neg h.hA)
  exact ⟨q,hq,hb,div_pos (hr.symm ▸ div_pos hv hy) (h.factors (.inl hb)).1⟩

theorem strict (hc : Ribbon w.f w.p M) (hz : Trajectory w.f z) (hm : ∀ t, z t ∈ M)
    (t : ℝ) : Z (z t) < -w.B := by
  have hw (s : ℝ) := h.floor hc (hm s)
  have hy := h.rot₁ hc (hm t)
  apply neg_lt_neg
  refine (hw t).lt_of_ne ?_
  intro he
  have hu : IsLocalMin (Gain.Z ∘ z) t := Eventually.of_forall fun s => he.symm.trans_le (hw s)
  have hd := (h.dZ (hz.ode t) hy.ne').deriv
  rw [hu.deriv_eq_zero,←he] at hd
  have ha : Gain.X w.f (z t)=0 := ((mul_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right h.posB.ne')).resolve_left
    (neg_ne_zero.mpr hy.ne'))
  exact hz.moving t (Gain.zero h.chart.1 hy.ne' ha (by rw [h.R₁,←he,sub_self];ring))

theorem finite_knot {N : Network w.f} (hm : N.Pivot w.p) (hq : q ∈ N.knots) :
    Z q = -w.B := by
  have hc : Ribbon w.f w.p N.support := .inr ⟨_,hm,rfl⟩
  have hy := h.rot₁ hc (N.knot_mem hq)
  have hw : 0 < q.2 := (div_pos_iff_of_pos_right hy).mp (h.posB.trans_le (h.floor hc (N.knot_mem hq)))
  have hs := N.isSaddle hq
  rcases hs.2.2 with ⟨_,hd⟩|⟨hv,_⟩
  swap; · exact (hw.ne' hv).elim
  have he := (finite_zero hw.ne' hs.2.1).2
  have hj : det w.f (affine q)=det (w.row 1).base (affine q) := Tilt.index _ _ _
  rw [hj] at hd
  have hx : affine q = w.s := by
    rcases h.one.all ((Tilt.fixed _ _).subset he) with hp|hp|hp|hp
    · exact (hd.not_gt (hp.symm ▸ h.one.marks.1.2)).elim
    · exact (hd.not_gt (hp.symm ▸ h.one.marks.2.1.2)).elim
    · exact (hd.not_gt (hp.symm ▸ h.one.marks.2.2.1.2)).elim
    exact hp
  have ht : q.1.2/q.2=1/w.B := congrArg Prod.snd (hx.trans w.seat)
  unfold Z Gain.Z
  field_simp [hy.ne',hw.ne',h.posB.ne'] at ht ⊢
  linarith only [ht]

end Roots
end Chambers.Trine.Data

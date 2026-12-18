import TrineRay261

/-! No part of a return about the leftmost mark can have
reciprocal ordinate below that of the finite saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable {w : Data} {Z U : ℝ} {q : Space} {S : Set Space}

def cone (w : Data) (c i : ℝ) (q : Space) := min (c-Gain.Z q) (i*w.L q)

theorem cZ (hy : q.1.2 ≠ 0) : ContinuousAt Gain.Z q := continuousAt_snd.div continuousAt_fst.snd hy
theorem cX (f : Coeff) (hy : q.1.2 ≠ 0) : ContinuousAt (Gain.X f) q :=
  (continuousAt_fst.fst.div continuousAt_fst.snd hy).add (continuousAt_const.mul ((cZ hy).pow 2))
theorem cL (w : Data) (hy : q.1.2 ≠ 0) : ContinuousAt w.L q :=
  (cX w.f hy).sub ((continuousAt_const.sub (cZ hy)).mul (continuousAt_const.sub (cZ hy)))

namespace Good
variable (h : w.Good) {c i : ℝ} {z : ℝ → Space} {t : ℝ}
include h

theorem dZ (hz : HasDerivAt z (compact w.f (z t)) t) (hy : (z t).1.2 ≠ 0) :
    HasDerivAt (Gain.Z ∘ z) (-(z t).1.2*Gain.X w.f (z t)*Gain.Z (z t)) t := by
  apply ((Lyap.Wrate hz).div (Lyap.Yrate hz) hy).congr_deriv
  obtain ⟨a,b,c,d,e⟩ := h.chart.1
  simp only [Gain.X,Gain.Z,compact,hom,a,b,c,d,e]
  field_simp;ring

theorem line_ne (hS : Ribbon w.f w.p S) (hq : q ∈ S) (hz : Gain.Z q < w.B) : w.L q ≠ 0 := by
  intro he
  have ht := h.turn_ok hS hq
  rw [show Gain.X w.f q = w.line (Gain.Z q) from sub_eq_zero.mp he] at ht
  exact (h.ray hz).not_ge ht

theorem orient (hS : Ribbon w.f w.p S) (hc : w.C < c) (hb : c < w.B) (hi : i ≠ 0) :
    Ribbon.Sided S (w.cone c i) := by
  have hh (q : Space) (hq : q ∈ S) := (h.rot₁ hS hq).ne'
  apply hS.test (fun q hq => (continuousAt_const.sub (cZ (hh _ hq))).min
    (continuousAt_const.mul (w.cL (hh _ hq)))) i hi
  intro z t hq hz he
  have h₁ : 0 ≤ c-Gain.Z (z t) := he.symm.trans_le (min_le_left _ _)
  have h₂ : 0 ≤ i*w.L (z t) := he.symm.trans_le (min_le_right _ _)
  have h₃ := h.line_ne hS hq ((sub_nonneg.mp h₁).trans_lt hb)
  have h₄ := h₂.lt_of_ne' (mul_ne_zero hi h₃)
  have he' : c-Gain.Z (z t) = 0 := by
    by_contra hn
    exact (lt_min (h₁.lt_of_ne' hn) h₄).ne' he
  have hj : Gain.Z (z t)=c := (sub_eq_zero.mp he').symm
  have hu : 0 < i*Gain.X w.f (z t) := by
    rcases mul_pos_iff.mp h₄ with hp|hp
    · have hl : 0 < w.line (Gain.Z (z t)) := by
        rw [hj];exact mul_pos (sub_pos.mpr (hb.trans h.hA)) (sub_pos.mpr hb)
      exact mul_pos hp.1 (hl.trans (sub_pos.mp hp.2))
    exact mul_pos_of_neg_of_neg hp.1
      (h.strip (hj.symm ▸ hc) (hj.symm ▸ hb) (h.turn_ok hS hq) (sub_nonpos.mp hp.2.le))
  have hd := (h.dZ hz (hh _ hq)).const_sub c
  have hg : (w.cone c i ∘ z) =ᶠ[𝓝 t] (fun s => c-Gain.Z (z s)) := by
    have hc' : ContinuousAt (fun t => i*w.L (z t)) t :=
      continuousAt_const.mul ((w.cL (hh _ hq)).comp hz.continuousAt)
    filter_upwards [hd.continuousAt.eventually_lt hc' (he'.trans_lt h₄)] with s hs
    exact min_eq_left hs.le
  change 0 < i*deriv (w.cone c i ∘ z) t
  simp only [comp_apply] at hd
  rw [hg.deriv_eq,hd.deriv,hj]
  linarith only [mul_pos (mul_pos hu (h.rot₁ hS hq)) (h.hC.trans hc)]

theorem meets (hS : Ribbon w.f w.p S) : ∃ q ∈ S, Gain.Z q = w.A := by
  obtain ⟨q,hq,u,_,he⟩ := hS.ray (v:=(1,0)) (by simp)
  refine ⟨q,hq,(div_eq_iff (h.rot₁ hS hq).ne').mpr ?_⟩
  have hu := congrArg Prod.snd he
  simp [Sense.vector,w.pole] at hu
  field_simp [h.posA.ne'] at hu
  linarith only [hu]

theorem floor (hS : Ribbon w.f w.p S) (hq : q ∈ S) : w.B ≤ Gain.Z q := by
  by_contra! ht
  obtain ⟨c,hc,hb⟩ := exists_between (max_lt ht h.hB)
  let i := w.L q
  have hi := h.line_ne hS hq ht
  have hp : 0 < w.cone c i q :=
    lt_min (sub_pos.mpr ((le_max_left _ _).trans_lt hc)) (mul_self_pos.mpr hi)
  obtain ⟨v,hv,he⟩ := h.meets hS
  rcases h.orient hS ((le_max_right _ _).trans_lt hc) hb hi with hh|hh
  · exact (hh _ hv).not_gt ((min_le_left _ _).trans_lt (by rw [he]; exact sub_neg.mpr (hb.trans h.hA)))
  exact hp.not_gt (hh q hq)

end Good
end Chambers.Trine.Data
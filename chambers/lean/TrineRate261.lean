import TrineContract261

/-! In the common coordinates the acceleration strictly
increases as the gaps contract, on the candidate side. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
variable {w : Data} {t x u : ℝ}

namespace bounds
variable (h : w.bounds)
include h

theorem velocity {z : ℝ → Data} {p q d : ℝ} (hz : z t = w)
    (ha : HasDerivAt (fun t => (z t).A) p t) (hb : HasDerivAt (fun t => (z t).B) q t)
    (hd : HasDerivAt (fun t => (z t).d) d t)
    (he : ∀ t, (z t).k=w.k ∧ (z t).v=w.v ∧ (z t).C=w.C)
    (hx : 0 ≤ x) (u : ℝ) :
    HasDerivAt (fun s => (z s).J x u) (-w.E x u p q d/(2*w.H x)) t := by
  obtain ⟨hL,h₁,h₂,h₃⟩ := h.scale hx
  have hH := hL.trans h₁
  have hP := hH.trans h₂
  have hP' : (z t).P x ≠ 0 := hz.symm ▸ hP.ne'
  have hL' : (z t).B₁ x ≠ 0 := hz.symm ▸ hL.ne'
  have hH' : (z t).H x ≠ 0 := hz.symm ▸ hH.ne'
  have hp : HasDerivAt (fun t => (z t).P x) p t := ha.const_add _
  have hq : HasDerivAt (fun t => (z t).B₁ x) q t := hb.const_add _
  have hr : HasDerivAt (fun t => (z t).H x) (w.H x/2*(p/w.P x+q/w.B₁ x)) t := by
    apply ((hp.mul hq).sqrt (mul_ne_zero hP' hL')).congr_deriv
    simp only [hz,Pi.mul_apply]
    change (p*w.B₁ x+w.P x*q)/(2*w.H x) = _
    field_simp;rw [h₃];ring
  have hn : HasDerivAt (fun t => (z t).N) ((w.k+1)*p-w.k*q) t := by
    simp only [N,(he _).1,(he _).2.1,(he _).2.2]
    apply ((ha.const_mul (w.k+1)).add (((hb.const_sub w.v).sub_const w.C).const_mul w.k)).congr_deriv
    ring
  have hu : HasDerivAt (fun t => (z t).U₂ x)
      (p*((2*w.k+1)*x-w.N)-w.P x*((w.k+1)*p-w.k*q)-d) t := by
    simp only [U₂,(he _).1]
    apply ((hp.mul (hn.const_sub _)).sub hd).congr_deriv
    simp only [hz];ring
  have hc : HasDerivAt (fun t => (z t).C₁ x) (-x/2*(p/(w.P x)^2+q/(w.B₁ x)^2)) t := by
    simp only [C₁,(he _).1,one_div]
    apply ((((hp.inv hP').add (hq.inv hL')).const_mul (x/2)).const_add _).congr_deriv
    simp only [hz];ring
  apply ((hu.div hr hH').add (hc.mul_const u)).congr_deriv
  simp only [hz,E,U₂,show x+w.A=w.P x from rfl]
  field_simp
  unfold P B₁
  ring

theorem raw (ht : 0 < t) (hx : 0 ≤ x) (u : ℝ) :
    HasDerivAt (fun s => (w.shrink s).J x u)
      (-(w.shrink t).E x u (w.A-w.C) (w.B-w.C) w.d/(2*(w.shrink t).H x)) t := by
  have hm (a : ℝ) : HasDerivAt (fun s => s*a) a t := by simpa using (hasDerivAt_id' t).mul_const a
  exact (h.shrink ht).velocity (z:=w.shrink) rfl ((hm _).const_add _) ((hm _).const_add _) (hm _)
    (fun _ => ⟨rfl,rfl,rfl⟩) hx u

theorem strict (ht : 0 < t) (hx : 0 ≤ x) (hu : -(x+w.C) ≤ u) :
    deriv (fun s => (w.shrink s).J x u) t < 0 := by
  have hs := h.shrink ht
  rw [(h.raw ht hx u).deriv]
  apply div_neg_of_neg_of_pos _ (mul_pos two_pos (hs.positive hx))
  apply neg_neg_of_pos
  have he := hs.speed hx hu
  have hh : (w.shrink t).E x u ((w.shrink t).A-(w.shrink t).C)
      ((w.shrink t).B-(w.shrink t).C) (w.shrink t).d = t*(w.shrink t).E x u (w.A-w.C) (w.B-w.C) w.d := by
    unfold E Data.shrink; ring
  rw [hh] at he
  exact pos_of_mul_pos_right he ht.le

theorem dominates (ht : t ∈ Ioo 0 1) (hx : 0 ≤ x) (hu : -(x+w.C) ≤ u) :
    w.J x u < (w.shrink t).J x u := by
  let F := fun t => (w.shrink t).J x u
  have he : StrictAntiOn F (Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht => (h.raw ht hx u).continuousAt.continuousWithinAt)
    (fun t ht => h.strict (show t ∈ Ioi 0 from interior_subset ht) hx hu)
  simpa [F,shrink_one] using he (mem_Ioi.mpr ht.1) (mem_Ioi.mpr zero_lt_one) ht.2

end bounds

theorem Good.shrink (h : w.Good) (ht : t ∈ Ioc 0 1) : (w.shrink t).Good := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h.bounds.shrink ht.1
  refine ⟨ha,hb,hc,hd,he,hf,?_⟩
  rcases ht.2.eq_or_lt with rfl|ht'
  · rw [shrink_one];exact h.last
  have hs := h.bounds.dominates ⟨ht.1,ht'⟩ h.v.le (neg_nonpos.mpr (add_pos h.v h.hC).le)
  simp only [J,mul_zero,add_zero] at hs
  exact (div_pos_iff_of_pos_right ((h.bounds.shrink ht.1).positive h.v.le)).mp
    ((div_pos h.last (h.bounds.positive h.v.le)).trans hs)

end Chambers.Trine.Data
import TrineBarrier261
import TrineUpper261

/-! A primitive by partial fractions avoids invoking a divergence
theorem on a region bounded by candidate arcs. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Chart Wheel
variable (w : Data)

def primitive (z : ℝ) :=
  w.g 0/(w.B*w.C)*Real.log z +
  w.g (-w.B)/(w.B*(w.B-w.C))*Real.log (z+w.B) +
  w.g (-w.C)/(w.C*(w.C-w.B))*Real.log (z+w.C)

def energy (j : ℝ) (q : Space) :=
  j*w.W q-j^2*Real.log (w.W q+j)+w.primitive (Z q)

namespace Good
variable {w} (h : w.Good) {j t : ℝ} {q : Space} {M : Set Space} {z : ℝ → Space}
include h

theorem dprim (ht : 0 < t) : HasDerivAt w.primitive (w.g t/(t*w.S t)) t := by
  have hB := (add_pos ht h.posB).ne'
  have hC := (add_pos ht h.hC).ne'
  have ha := (Real.hasDerivAt_log ht.ne').const_mul (w.g 0/(w.B*w.C))
  have hb := (((hasDerivAt_id' t).add_const w.B).log hB).const_mul (w.g (-w.B)/(w.B*(w.B-w.C)))
  have hc := (((hasDerivAt_id' t).add_const w.C).log hC).const_mul (w.g (-w.C)/(w.C*(w.C-w.B)))
  apply ((ha.add hb).add hc).congr_deriv
  unfold S g
  field_simp [ht.ne',h.posB.ne',h.hC.ne',sub_ne_zero.mpr h.hB.ne,sub_ne_zero.mpr h.hB.ne'];ring

theorem cE (hy : y q ≠ 0) (ht : 0 < Z q) (hw : w.W q+j ≠ 0) : ContinuousAt (w.energy j) q := by
  have he := h.cW hy ht.le
  exact ((continuousAt_const.mul he).sub (continuousAt_const.mul ((he.add continuousAt_const).log hw))).add
    ((h.dprim ht).continuousAt.comp (cZ' hy))

theorem rate (hz : HasDerivAt z (compact w.f (z t)) t) (hy : y (z t) ≠ 0)
    (ht : 0 < Z (z t)) (hw : w.W (z t)+j ≠ 0) :
    HasDerivAt (w.energy j ∘ z)
      (y (z t)*w.W (z t)^2/(w.W (z t)+j)*
        (j*w.α (Z (z t))*(w.W (z t)+j)-w.cut j (Z (z t)))) t := by
  have ha := h.dw hz hy ht.le
  have hb := (h.dprim ht).comp t (h.dz hz hy)
  have hc := ((ha.add_const j).log hw).const_mul (j^2)
  apply (((ha.const_mul j).sub hc).add hb).congr_deriv
  simp only [comp_apply]
  rw [←w.eval,show X (z t)=w.W (z t)*w.S (Z (z t)) from (div_mul_cancel₀ _ (h.s_pos ht.le).ne').symm]
  field_simp [ht.ne',(h.s_pos ht.le).ne'];ring

theorem barrier_free (hb : w.Barrier j) : w.f ∈ U ∧ NoOrbit w.f := by
  apply h.reject
  intro M hc
  have hy (q : Space) (hq : q ∈ M) := (h.lower hc hq).1
  have hv (q : Space) (hq : q ∈ M) := h.nonedge hb hc hq
  have hw (q : Space) (hq : q ∈ M) := h.guarded hb hc hq
  apply hc.no_increase (fun q hq => h.cE (hy _ hq).ne' (hv _ hq) (hw _ hq).ne')
  intro z hz hs
  have hd (t : ℝ) := h.rate (hz.ode t) (hy _ (hs t)).ne' (hv _ (hs t)) (hw _ (hs t)).ne'
  have he (t : ℝ) : 0 < j*w.α (Z (z t))*(w.W (z t)+j)-w.cut j (Z (z t)) :=
    sub_pos.mpr ((hb.2 _ (hv _ (hs t)).le).trans
      (mul_pos (mul_pos hb.1 (h.α_pos (hv _ (hs t)).le)) (hw _ (hs t))))
  constructor
  · apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    exact mul_nonneg (div_nonneg (mul_nonneg (hy _ (hs t)).le (sq_nonneg _)) (hw _ (hs t)).le) (he t).le
  rintro ⟨v,hv'⟩
  obtain ⟨t,ht⟩ := h.moves hz (fun t => neg_ne_zero.mp (hy _ (hs t)).ne')
  have hr := (hd t).deriv
  rw [show w.energy j ∘ z = fun _ => v from funext hv',deriv_const] at hr
  have hh : w.W (z t) ≠ 0 := div_ne_zero (by rw [w.X_id];exact neg_ne_zero.mpr ht) (h.s_pos (hv _ (hs t)).le).ne'
  exact (mul_pos (div_pos (mul_pos (hy _ (hs t)) (sq_pos_of_ne_zero hh)) (hw _ (hs t))) (he t)).ne hr

end Good
end Chambers.Trine.Data
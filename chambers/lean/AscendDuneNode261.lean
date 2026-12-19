/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendPositiveSink261

/-! The sign-reversed damping exclusion. -/
noncomputable section
namespace ChamberInputs.SmallSource
open Set FourCycles FourCycles.Oblique
open FourCycles.Perko.Chart
variable {p:Params}
theorem damping_above_force {c : Perko.Chart} (L : Loop c.field) {b : ℝ}
    (hb : b ≠ 0) (h : ∀ t, c.damping (y L t) > b*(Real.exp (-c.q*u L t)*c.R (y L t))) :
    False := by
  obtain ⟨E,hpe,hE⟩ := periodic_energy L
  let w := scaled L
  let f := fun t => Real.exp (-c.q*u L t)*c.R (y L t)
  let a := fun t => c.damping (y L t)
  let H := fun t => w t^2/2-E t
  let V := fun t => -(1+b*w t)*Real.exp (b^2*H t-b*w t)
  have hw (t) : HasDerivAt w (a t*w t+f t) t := scaled_velocity L t
  have hH (t) : HasDerivAt H (w t*f t) t := by
    have he : HasDerivAt E (a t*w t^2) t := hE t
    refine ((((hw t).pow 2).div_const 2).sub he).congr_deriv ?_
    ring
  have hV (t) : HasDerivAt V
      (b^2*Real.exp (b^2*H t-b*w t)*(a t-b*f t)*w t^2) t := by
    refine ((((hw t).const_mul b).const_add 1).fun_neg.mul
      (((hH t).const_mul (b^2)).sub ((hw t).const_mul b)).exp).congr_deriv ?_
    dsimp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    ring
  have hp : Function.Periodic V L.T := by
    intro t
    unfold V H w scaled u v y
    rw [L.per,hpe]
  have hu (t) : 0 < b^2*Real.exp (b^2*H t-b*w t)*(a t-b*f t) :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hb) (Real.exp_pos _)) (sub_pos.mpr (h t))
  have hm : Monotone V := monotone_of_deriv_nonneg
    (fun s => (hV s).differentiableAt)
    (fun s => (hV s).deriv.symm ▸ mul_nonneg (hu s).le (sq_nonneg _))
  have hd (s : ℝ) : deriv (y L) s = 0 := by
    have hs (t : ℝ) : V s ≤ V t := by
      obtain ⟨v,hv,he⟩ := hp.exists_mem_Ioc L.pos t s
      exact (hm hv.1.le).trans_eq he.symm
    have hz : deriv V s = 0 := (show IsLocalMin V s from
      Filter.Eventually.of_forall hs).deriv_eq_zero
    rw [(hV s).deriv,mul_eq_zero,sq_eq_zero_iff] at hz
    have hw' := hz.resolve_left (hu s).ne'
    have hv := (mul_eq_zero.mp hw').resolve_left (Real.exp_ne_zero _)
    rw [(y_velocity L s).deriv,hv,mul_zero]
  apply frame.nonconstant L (y L 0)
  intro s
  rw [height]
  exact is_const_of_deriv_eq_zero (fun t => (y_velocity L t).differentiableAt) hd s 0

theorem nodal_force {c : Perko.Chart} (hg : c.g = 0) (hq : 1 < c.q)
    (hc : c.C < 0) (hj : 0 < c.j) (hb : 0 < c.B)
    {s : ℝ} (hs : 0 < s) (hr : c.R s = 0) (ht : 0 < c.damping s) :
    ∃ b, b < 0 ∧ ∀ z > 0, c.damping z > b*(Real.exp (-c.q*Real.log z)*c.R z) := by
  have hd (z : ℝ) : c.damping z = c.d+c.B*z := by simp [damping,hg]
  have he (z : ℝ) : c.R z = c.C*z^2+c.e*z+c.j := by
    simp [Perko.Chart.R,Perko.Chart.field,Poly.eval,hg]
  rw [he] at hr
  rw [hd] at ht
  let J := c.j/s
  have hJ : 0 < J := div_pos hj hs
  let f := fun z => -c.C*Real.exp ((1-c.q)*Real.log z)+J*Real.exp (-c.q*Real.log z)
  have hf (z : ℝ) : 0 < f z :=
    add_pos (mul_pos (neg_pos.mpr hc) (Real.exp_pos _)) (mul_pos hJ (Real.exp_pos _))
  have hR (z : ℝ) (h : 0 < z) : Real.exp (-c.q*Real.log z)*c.R z = (s-z)*f z := by
    have hx : c.R z = (s-z)*(-c.C*z+J) := by
      rw [he]
      have := hs.ne'
      unfold J
      field_simp
      linear_combination z*hr
    rw [hx]
    unfold f
    rw [show (1-c.q)*Real.log z = -c.q*Real.log z+Real.log z by ring,
      Real.exp_add,Real.exp_log h]
    ring
  have hm : AntitoneOn f (Ioi 0) := by
    intro x hx y hy hxy
    have ht := Real.log_le_log hx hxy
    have h₁ : 1-c.q ≤ 0 := (sub_neg.mpr hq).le
    have h₂ : -c.q ≤ 0 := (neg_neg_of_pos (zero_lt_one.trans hq)).le
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht h₁)) (neg_pos.mpr hc).le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht h₂)) hJ.le)
  let b := -c.B/f s
  have hp : b < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hb) (hf s)
  refine ⟨b,hp,?_⟩
  have heq : b*f s = -c.B := div_mul_cancel₀ _ (hf s).ne'
  intro z hz
  rw [hd,hR z hz]
  have hn : (s-z)*f s ≤ (s-z)*f z := by
    rcases le_total z s with h|h
    · exact mul_le_mul_of_nonneg_left (hm hz hs h) (sub_nonneg.mpr h)
    · exact mul_le_mul_of_nonpos_left (hm hs hz h) (sub_nonpos.mpr h)
  apply lt_of_le_of_lt (mul_le_mul_of_nonpos_left hn hp.le)
  rw [mul_left_comm b,heq]
  linarith only [ht]

theorem line_intercept (d : Definite.Direction p) (hg : d.v.g = 0)
    (hi : d.X 0 ∈ Ioo (-1) p.A) : 0 < d.v.j := by
  let z := zeroTraceLine p (d.X 0)
  let t := chart p d.r z
  have he : t.2 = 0 := d.YX 0
  have htr := (raw_trace p d.r d.det.ne' z).trans (zeroTrace p d.den.ne' (d.X 0))
  change d.v.field.trace t = 0 at htr
  have hz : dampingNumerator p d.r z = 0 := by
    rw [← d.projected,d.YX,Definite.Direction.poly,hg]
    ring
  have hn : Q p d.r ≠ -(1/2) := by linarith only [d.index]
  have hx := (raw_velocity p d.r d.root d.det.ne' z).trans
    (velocity_at_zero p d.r d.den.ne' hn _ hz)
  have hvel : 0 < (d.v.field.eval t).1 := by
    rw [hx]
    exact mul_pos (mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (neg_neg_of_pos d.det) d.tpos) (sub_neg.mpr hi.2)) (by linarith [hi.1])
  dsimp only [Field.trace,Field.eval,Perko.Chart.field,Poly.eval,Poly.dx,Poly.dy] at hvel htr
  rw [he] at hvel htr
  have hu : 0 < d.v.q := d.index
  nlinarith only [hvel,congrArg (fun x => x*t.1) htr,
    mul_nonneg (show 0 ≤ d.v.q+1 by linarith) (sq_nonneg t.1)]


end ChamberInputs.SmallSource

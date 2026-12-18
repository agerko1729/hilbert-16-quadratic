import CrowdSwing261

/-! A periodic oscillation requires a damping zero
strictly below the high reciprocal endpoint. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
variable {w : Binest.Data} {K : Set Plane}
def work (v : Plane) := v.1^2+2*v.2^2
theorem work_d {x : ℝ→Plane} {t : ℝ} (hd : HasDerivAt x (response w (x t)) t) :
    HasDerivAt (work ∘ x) (2*H w (see w (x t))*(x t).1^2) t := by
  have h₁ : HasDerivAt (fun t=>(x t).1) (response w (x t)).1 t := hd.fst
  have h₂ : HasDerivAt (fun t=>(x t).2) (response w (x t)).2 t := hd.snd
  refine ((h₁.fun_pow 2).fun_add ((h₂.fun_pow 2).const_mul 2)).congr_deriv ?_
  simp [response,swing];ring

theorem Roots.finishes (h : Roots w) (hc : Binest.Circle (C w) w.a K) : freq w<w.P*w.X := by
  by_contra! hn
  obtain ⟨x,hx,_,⟨T,hT,ht⟩,he⟩ := hc.orbit
  have hP : 0<w.P := by unfold Binest.Data.P;linarith only [h.lo]
  let y := lens w ∘ x
  have hm (t : ℝ) := he ▸ mem_range_self t
  have hp (t : ℝ) : x t∈J w := h.slab_disk hc (Binest.in_disk (hm t))
  have hd (t : ℝ) : HasDerivAt y (response w (y t)) t := by
    have hk := hx t
    rw [field_eval] at hk
    simpa only [one_smul,y,comp_apply] using (h.lens_d (s:=1) (by simpa using hk) (hp t))
  have hv (t : ℝ) := h.see_mem (h.lens_mem (hp t))
  have hr (t : ℝ) : 0<H w (see w (y t)) :=
    div_pos (mul_pos (add_pos (hv t).1 h.B)
      (sub_pos.mpr ((mul_lt_mul_of_pos_left (hv t).2 hP).trans_le hn))) (hv t).1
  let f := work ∘ y
  have hder (t : ℝ) := work_d (hd t)
  have ha : Monotone f := monotone_of_deriv_nonneg (fun t=>(hder t).differentiableAt)
    (fun t=>by rw [(hder t).deriv];exact mul_nonneg (mul_pos (by norm_num) (hr t)).le (sq_nonneg _))
  have hz (t : ℝ) : (y t).1=0 := by
    have hne : t<t+T := lt_add_of_pos_right _ hT
    have he : f (t+T)=f t := congrArg (work ∘ lens w) (ht t)
    have he' : IsLocalMax f t := by
      filter_upwards [Iio_mem_nhds hne] with s hs
      exact (ha hs.le).trans_eq he
    have hg := he'.hasDerivAt_eq_zero (hder t)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hg).resolve_left (mul_pos (by norm_num) (hr t)).ne')
  have hy : HasDerivAt (fun t=>(y t).1) (response w (y 0)).1 0 := (hd 0).fst
  have he : (response w (y 0)).1=0 := by rw [←hy.deriv,funext hz,deriv_const]
  have hj : y 0=0 := by
    simp only [response,swing,hz,mul_zero,zero_sub,neg_eq_zero] at he
    exact Prod.ext (hz 0) ((mul_eq_zero.mp he).resolve_left (mul_pos (by norm_num) (h.rate_pos (hv 0))).ne')
  have hh := h.state_lens (hp 0)
  change state w (y 0)=x 0 at hh
  rw [hj,h.state_base] at hh
  exact hc.around.1 (hh.symm ▸ hm 0)
end Chambers.Fence.Crowd

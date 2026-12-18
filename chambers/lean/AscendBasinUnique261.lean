import AscendBasinPeak261

/-! A weighted secant formula eliminates the quadratic pole.
It rules out collisions away from the mark in the upper half-plane. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement
open Bautin (model)
variable {p : Params} {x y : ℝ} {m a : Plane}

theorem Area.c_pos (h : Area p) : 0<c₁ p :=
  mul_pos (mul_pos (by linarith only [h.large]) h.pos) h.t_pos

theorem weighted (hx : 0<x) (hy : 0<y) (hr : p.R y=p.R x) (hn : x≠y) :
    x*(2*x+y)*slope p x + y*(x+2*y)*slope p y =
      (y-x)^2*(2*(x+y)*p.C+c₁ p/(x*y)) := by
  let S := (x+y)*p.C+p.e-c₁ p/(x*y)-c₂ p*(x+y)/(x*y)^2
  have he : p.R y-p.R x=(y-x)*S := by
    rw [p.R_expand hy.ne',p.R_expand hx.ne']
    unfold S c₁ c₂
    field_simp;ring
  have hs : S=0 := (mul_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr hr))).resolve_left (sub_ne_zero.mpr hn.symm)
  have hv : x*(2*x+y)*(slope p x-S)+y*(x+2*y)*(slope p y-S)=
      (y-x)^2*(2*(x+y)*p.C+c₁ p/(x*y)) := by
    unfold S Confinement.slope
    field_simp;ring
  simpa only [hs,sub_zero] using hv

theorem Area.unique (h : Area p) (hx : 0<x) (hy : 0<y) (hr : p.R y=p.R x)
    (hl : slope p x≤0) (hu : slope p y≤0) : x=y := by
  by_contra hn
  change x≠y at hn
  rcases le_or_gt 0 p.C with hc|hc
  · have hv := weighted hx hy hr hn
    have hp := h.c_pos
    have ht := sq_pos_of_ne_zero (sub_ne_zero.mpr hn.symm)
    have he : 0<(y-x)^2*(2*(x+y)*p.C+c₁ p/(x*y)) := by positivity
    rw [←hv] at he
    exact he.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu))
  have hq : 0<p.q := h.ne.lt_or_gt.resolve_left fun hq => hc.not_ge (h.negative_C hq).le
  have hf : StrictAntiOn p.R (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · exact fun _ hz => (slope_deriv p (ne_of_gt hz)).continuousAt.continuousWithinAt
    intro z hz
    have hh : 0<z := interior_subset hz
    rw [(slope_deriv p hh.ne').deriv]
    exact slope_neg p (h.bounds hq) hh (.inr hc.le)
  exact hn (hf.injOn hx hy hr.symm)

theorem Area.same (h : Area p) (hx : p.field.eval a=0) (hy : p.field.eval m=0)
    (hu : 0<a.2) (hv : 0<m.2) (hl : 0≤p.field.det a) (hr : 0≤p.field.det m) : a=m := by
  obtain ⟨_,hx,hR,hd,_⟩ := axis_zero h hx
  obtain ⟨_,hy,hS,he,_⟩ := axis_zero h hy
  rw [hd] at hl
  rw [he] at hr
  have hy' := h.unique hu hv (hS.trans hR.symm)
    (nonpos_of_mul_nonneg_right hl (neg_neg_of_pos hu)) (nonpos_of_mul_nonneg_right hr (neg_neg_of_pos hv))
  exact Prod.ext (by rw [hx,hy,hy']) hy'

theorem Area.other_trace (h : Area p) (hx : p.field.eval a=0) (hy : p.field.eval m=0)
    (hv : 0<m.2) (hr : 0≤p.field.det m) (hn : a≠m) : p.field.trace a≠0 := by
  intro ht
  obtain ⟨ha,_,hR,_,he⟩ := axis_zero h hx
  rw [he,Params.h,div_eq_zero_iff,mul_eq_zero] at ht
  rcases ht.resolve_right ha with hl|hl
  · have hu : 0<a.2 := by linarith only [hl,h.pos]
    have hd : 0<p.field.det a := by
      rw [(axis_zero h hx).2.2.2.1,sub_eq_zero.mp hl]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.pos) h.end_slope
    exact hn (h.same hx hy hu hv hd.le hr)
  have hh : a.2= -1 := by linarith
  rw [hh] at hR
  exact h.R_one.ne' hR

end Chambers.Ascend.Basin

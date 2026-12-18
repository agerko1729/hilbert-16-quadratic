/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberNegativeMass.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefMassBridge261

/-!
At any negative-index upper homoclinic with nonnegative active
residue and positive inactive residue, the total signed adjoint
mass and its first moment are positive. A smooth primitive
compares the integrands pointwise. There is no requirement of
a second orbit or an opposing pole.
-/
namespace ChamberNegativeMass
noncomputable section
open Set Filter MeasureTheory FourCycles
open FourCycles.Saddle ChamberPressure ChamberRight ChamberBranches
open scoped Topology
variable {p : Params} {q a u y z l s m v x : ℝ}

private theorem power (a : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => y^a) (a*y^a/y) y := by
  convert! Real.hasDerivAt_rpow_const (p:=a) (Or.inl hy.ne') using 1
  rw [Real.rpow_sub_one hy.ne']; ring

private def G (q a z : ℝ) := a*(z-1)-(1+q*(z-1))*(z^a-1)
private def H (q a z : ℝ) := a-q*(z^a-1)-(1+q*(z-1))*(a*z^a/z)

private theorem DG (hz : 0 < z) : HasDerivAt (G q a) (H q a z) z := by
  have h := (hasDerivAt_id' z).sub_const 1
  refine ((h.const_mul a).fun_sub (((h.const_mul q).const_add 1).fun_mul
    ((power a hz).sub_const 1))).congr_deriv ?_
  unfold H; ring

private theorem DH (hz : 0 < z) :
    HasDerivAt (H q a) (a*z^a/z^2*(1-2*q-a+(-q)*(a+1)*(z-1))) z := by
  have h := hasDerivAt_id' z
  have h₁ := power a hz
  have h₂ := (((h.sub_const 1).const_mul q).const_add 1).fun_mul ((h₁.const_mul a).fun_div h hz.ne')
  refine ((((h₁.sub_const 1).const_mul q).const_sub a).fun_sub h₂).congr_deriv ?_
  field_simp; ring

private theorem Gpos (hq : q < 0) (ha : 0 < a) (hb : a ≤ 1-2*q) (hz : 1 < z) :
    0 < G q a z := by
  have hl : StrictMonoOn (H q a) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x hx => (DH (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx
    change 1 < x at hx
    have h₀ := zero_lt_one.trans hx
    have h₁ := sub_pos.mpr hx
    have h₂ := sub_nonneg.mpr hb
    have h₃ := neg_pos.mpr hq
    rw [(DH h₀).deriv]
    positivity
  have hc : StrictMonoOn (G q a) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x hx => (DG (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx
    change 1 < x at hx
    rw [(DG (zero_lt_one.trans hx)).deriv,←show H q a 1=0 by simp [H]]
    exact hl (mem_Ici.mpr le_rfl) hx.le hx
  simpa only [show G q a 1=0 by simp [G]] using hc (mem_Ici.mpr le_rfl) hz.le hz

private def chord (q a u y : ℝ) := y^q*(u^a-y^a)/(u-y)

/-- The two splitting tests correspond to a=−2q and a=1−2q. -/
private theorem decreases (hq : q < 0) (ha : 0 < a) (hb : a ≤ 1-2*q) :
    StrictAntiOn (chord q a u) (Ioo 0 u) := by
  have hd (y : ℝ) (hy : y ∈ Ioo 0 u) :
      HasDerivAt (chord q a u) (-y^q*y^a/(u-y)^2*G q a (u/y)) y := by
    have hy' := hy.1
    have hpow := (Real.rpow_pos_of_pos hy.1 a).ne'
    refine (((power q hy.1).fun_mul ((power a hy.1).const_sub (u^a))).fun_div
      ((hasDerivAt_id' y).const_sub u) (sub_pos.mpr hy.2).ne').congr_deriv ?_
    unfold G
    rw [Real.div_rpow (hy.1.trans hy.2).le hy.1.le a]
    field_simp; ring
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro y hy
  have hy' := hy.1
  have hgap := sub_pos.mpr hy.2
  have hG := Gpos hq ha hb ((one_lt_div hy').mpr hy.2)
  rw [(hd y hy).deriv,neg_mul,neg_div,neg_mul,neg_neg_iff_pos]
  positivity


private def quartic (p : Params) (y : ℝ) :=
  ((p.C*y+p.e)*y+p.j-p.A*p.t)*y^2+(p.A-1)*p.A*p.t*y+p.q*p.A^2*p.t^2

private theorem value (p : Params) (hy : y ≠ 0) : quartic p y=p.R y*y^2 := by
  rw [p.R_expand hy]; unfold quartic; field_simp

structure Roots (p : Params) (l u : ℝ) where
  s : ℝ
  m : ℝ
  v : ℝ
  s0 : 0 < s
  sl : s < l
  lm : l < m
  ma : m ≤ p.A
  au : p.A < u
  v0 : 0 < v
  v1 : v < 1
  R : ∀ y, 0 < y → p.R y=p.C*(y-s)*(y-m)*(y-u)*(y+v)/y^2

/-- Three applications of the intermediate value theorem and the
saddle equation give the four simple factors. -/
theorem roots (hl : 0 < l) (ha : l < p.A) (hu : p.A < u) (hq : -1/2 < p.q) (hq' : p.q < 0)
    (hα : 0 ≤ p.α) (hβ : 0 < p.β) (hr : p.R u=0) (hb : 0 < p.R l) :
    Nonempty (Roots p l u) := by
  have hp := hl.trans ha
  have ht : 0 < p.t := by unfold Params.t; apply inv_pos.mpr; linarith only [hq]
  have hc : Continuous (quartic p) := by unfold quartic; fun_prop
  have hneg : quartic p 0 < 0 := by
    simp only [quartic,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0)]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq' (by positivity)) (by positivity)
  have hpos : 0 < quartic p l := by rw [value _ hl.ne']; positivity
  have hhigh : quartic p p.A ≤ 0 := by
    rw [value _ hp.ne']
    unfold Params.α at hα
    rw [le_div_iff₀ (by positivity),zero_mul,neg_nonneg] at hα
    exact mul_nonpos_of_nonpos_of_nonneg hα (sq_nonneg _)
  have hlast : 0 < quartic p (-1) := by
    rw [value _ (by norm_num)]
    unfold Params.β at hβ
    rw [div_pos_iff_of_pos_right (by positivity)] at hβ
    positivity
  have hu' : quartic p u=0 := by rw [value _ (hp.trans hu).ne',hr,zero_mul]
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Ioo hl.le hc.continuousOn ⟨hneg,hpos⟩
  obtain ⟨m,hm,hm'⟩ := intermediate_value_Ioc' ha.le hc.continuousOn ⟨hhigh,hpos⟩
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Ioo' (by norm_num : (-1:ℝ) ≤ 0) hc.continuousOn ⟨hneg,hlast⟩
  refine ⟨⟨s,m,-w,hs.1,hs.2,hm.1,hm.2,hu,neg_pos.mpr hw.2,by linarith only [hw.1],?_⟩⟩
  let a := p.e+p.C*u
  let b := p.j-p.A*p.t+a*u
  let c := (p.A-1)*p.A*p.t+b*u
  let P (y : ℝ) := ((p.C*y+a)*y+b)*y+c
  let Z (y : ℝ) := (p.C*y+(a+p.C*m))*y+b+(a+p.C*m)*m
  let W (y : ℝ) := p.C*y+a+p.C*(m+s)
  have h₁ (y : ℝ) : quartic p y=(y-u)*P y := by
    rw [←sub_zero (quartic p y),←hu']
    unfold quartic P c b a; ring
  have h₁' (y : ℝ) (hy : y<u) (hh : quartic p y=0) : P y=0 := by
    rw [h₁] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hy.ne)
  have h₂ (y : ℝ) : P y=(y-m)*Z y := by
    rw [←sub_zero (P y),←h₁' m (hm.2.trans_lt hu) hm']
    unfold P Z; ring
  have h₂' (y : ℝ) (hy : y<m) (hh : quartic p y=0) : Z y=0 := by
    have ht := h₁' y (hy.trans (hm.2.trans_lt hu)) hh
    rw [h₂] at ht
    exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hy.ne)
  have h₃ (y : ℝ) : Z y=(y-s)*W y := by
    rw [←sub_zero (Z y),←h₂' s (hs.2.trans hm.1) hs']
    unfold Z W; ring
  have h₄ : W w=0 := by
    have ht := h₂' w ((hw.2.trans hl).trans hm.1) hw'
    rw [h₃] at ht
    exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr (hw.2.trans hs.1).ne)
  intro y hy
  rw [eq_div_iff (pow_ne_zero _ hy.ne'),←value _ hy.ne',h₁,h₂,h₃,
    show W y = p.C*(y-w) by unfold W at h₄ ⊢; linarith only [h₄]]
  ring



private def test (a u y : ℝ) := (y^a-u^a)/a

private theorem Dtest (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (test a u) (y^(a-1)) y := by
  refine (((power a hy).sub_const (u^a)).div_const a).congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne']; field_simp

namespace Roots
variable (h : Roots p l u)
private def K (a y : ℝ) :=
  chord p.q a u y*(y/(y-h.s))*((1+y)/(y+h.v))/(p.C*a)

private theorem pos (hy : y ∈ Ioo l u) (ha : 0 < a) (hc : 0 < p.C) :
    0 < h.K a y := by
  have h₀ := (h.s0.trans h.sl).trans hy.1
  have h₁ := h.v0
  have h₂ := sub_pos.mpr (h.sl.trans hy.1)
  have h₃ := sub_pos.mpr hy.2
  have h₄ := sub_pos.mpr (Real.rpow_lt_rpow h₀.le hy.2 ha)
  unfold K chord
  positivity

private theorem anti (hq : p.q < 0) (hc : 0 < p.C) (ha : 0 < a) (hb : a ≤ 1-2*p.q) :
    StrictAntiOn (h.K a) (Ioo l u) := by
  intro x hx y hy hxy
  have h₀ := (h.s0.trans h.sl).trans hx.1
  have h₁ := h.v0
  have h₂ := sub_pos.mpr (h.sl.trans hx.1)
  have h₃ := sub_pos.mpr (h.sl.trans hy.1)
  have h₄ := h₀.trans hxy
  have h₅ := sub_pos.mpr hy.2
  have h₆ := sub_pos.mpr (Real.rpow_lt_rpow h₄.le hy.2 ha)
  have ht := decreases hq ha hb ⟨h₀,hx.2⟩ ⟨h₄,hy.2⟩ hxy
  have hv : 0 < chord p.q a u y := by unfold chord; positivity
  have hg : y/(y-h.s) < x/(x-h.s) := by
    rw [div_lt_div_iff₀ h₃ h₂]
    linarith only [mul_lt_mul_of_pos_left hxy h.s0]
  have hf : (1+y)/(y+h.v) < (1+x)/(x+h.v) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_pos (sub_pos.mpr h.v1) (sub_pos.mpr hxy)]
  unfold K
  exact div_lt_div_of_pos_right
    (mul_lt_mul'' (mul_lt_mul'' ht hg hv.le (by positivity)) hf (by positivity) (by positivity))
    (mul_pos hc ha)

private theorem pressure (hq : p.q < 0) (hc : 0 < p.C) (ha : 0 < a) (hb : a ≤ 1-2*p.q)
    (hy : y ∈ Ioo l u) (hne : y ≠ h.m) :
    h.K a h.m * y^(-p.q)*p.R y < test a u y * p.h y := by
  have hy' := (h.s0.trans h.sl).trans hy.1
  have hm : h.m ∈ Ioo l u := ⟨h.lm,h.ma.trans_lt h.au⟩
  have hi : h.K a h.m*(h.m-y) < h.K a y*(p.A-y) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (sub_le_sub_right h.ma y) (h.pos hy ha hc).le)
    rcases hne.lt_or_gt with hl|hr
    · exact mul_lt_mul_of_pos_right (h.anti hq hc ha hb hy hm hl) (sub_pos.mpr hl)
    exact mul_lt_mul_of_neg_right (h.anti hq hc ha hb hm hy hr) (sub_neg.mpr hr)
  let T := p.C*y^(-p.q)*(y-h.s)*(u-y)*(y+h.v)/y^2
  have h₁ := sub_pos.mpr (h.sl.trans hy.1)
  have h₂ := sub_pos.mpr hy.2
  have h₃ := h.v0
  have ht : 0 < T := by unfold T; positivity
  have hd : h.K a y*(p.A-y)*T=test a u y*p.h y := by
    unfold K chord test Params.h T
    rw [Real.rpow_neg hy'.le]; field_simp; ring
  rw [←hd,h.R _ hy']
  convert mul_lt_mul_of_pos_right hi ht using 1
  unfold T; ring

include h in
theorem slope_signs (hp : p.saddleRange) (hq : -1/2 < p.q) (hc : 0 < p.C) :
    Saddle.slope p u < 0 ∧ 0 < deriv p.R u := by
  let W (y : ℝ) := p.C*(y-h.s)*(y-h.m)*(y+h.v)/y^2
  have h₀ := hp.1.trans h.au
  have h₂ := sub_pos.mpr h.au
  have hm := sub_pos.mpr (h.ma.trans_lt h.au)
  have hs := sub_pos.mpr ((h.sl.trans h.lm).trans (h.ma.trans_lt h.au))
  have hv := h.v0
  have hd : 0 < W u := by unfold W; positivity
  have hW : DifferentiableAt ℝ W u := by unfold W; fun_prop (disch := positivity)
  have he : p.R =ᶠ[𝓝 u] (fun y => (y-u)*W y) := by
    filter_upwards [eventually_gt_nhds h₀] with y hy
    rw [h.R y hy]; unfold W; ring
  have hr : HasDerivAt p.R (W u) u := by
    refine ((((hasDerivAt_id' u).sub_const u).fun_mul hW.hasDerivAt).congr_of_eventuallyEq he).congr_deriv ?_
    ring
  have hz : p.R u=0 := by rw [h.R _ h₀,sub_self,mul_zero,zero_mul,zero_div]
  have hw : HasDerivAt (Saddle.W p) (-S p u*W u/((u-p.A)*(1+u))) u := by
    have L := hasDerivAt_id' u
    have H := ((S_deriv p h₀).neg.fun_mul hr).fun_div
      ((L.sub_const p.A).fun_mul (L.const_add 1)) (show (u-p.A)*(1+u)≠0 by positivity)
    refine H.congr_deriv ?_
    simp only [hz,Pi.neg_apply,mul_zero,zero_mul,zero_add,sub_zero]
    field_simp
  refine ⟨?_,by rw [hr.deriv]; exact hd⟩
  have hk := (W_deriv_all p hp (by linarith only [hq]) h₀ h.au.ne').unique hw
  apply neg_of_mul_neg_left _ (heightD_right p h₀ h.au).le
  rw [hk]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (S_pos p h₀)) hd) (by positivity)

end Roots



private def primitive (p : Params) (f g : Branch) (a u k y : ℝ) :=
  test a u y*E f g y + (f.factor p k y-g.factor p k y)

variable {w : ℝ → ℝ} {f g : Branch} {k b : ℝ}

private theorem variation (F : ChamberAscentRows.Pair p f g l u b) (ha : 0 < a)
    (hy : y ∈ Ioo l u) :
    HasDerivAt (primitive p f g a u k) (y^(a-1)*E f g y-
      (test a u y*p.h y-k*y^(-p.q)*p.R y)*(f.H y/f.X y-g.H y/g.X y)) y := by
  have hy' := F.lo.trans hy.1
  have h := F.rise.motion _ hy
  have H := F.fall.motion _ hy
  have ht := (Dtest (u:=u) ha hy').fun_mul (h.adjoint.fun_sub H.adjoint)
  have ha := (h.accumulate (j:=k) hy').fun_sub (H.accumulate (j:=k) hy')
  refine (ht.fun_add ha).congr_deriv ?_
  unfold Branch.weightD Branch.factorD E
  rw [show y^(-1-p.q)=y^(-p.q)/y by rw [show -1-p.q= -p.q-1 by ring,Real.rpow_sub_one hy'.ne']]
  field_simp
  ring

/-- Every smooth multiplier vanishing at u kills the unstable
exponential, since R has a simple zero there. -/
private theorem saddle_limit {F : ℝ → ℝ} (h₀ : 0 < u) (hr : p.R u=0)
    (hd : deriv p.R u≠0) (hf : DifferentiableAt ℝ F u) (hs : F u=0)
    (hw : Tendsto (fun y => p.R y*w y) (𝓝[Ioo l u] u) (𝓝 0)) :
    Tendsto (fun y => F y*w y) (𝓝[Ioo l u] u) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[Ioo l u] u) (𝓝 u) := continuousWithinAt_id
  have h₁ := (continuousAt_dslope_same.mpr hf).tendsto.comp hi
  have h₂ := (continuousAt_dslope_same.mpr (Confinement.slope_deriv p h₀.ne').differentiableAt).tendsto.comp hi
  have hne : dslope p.R u u ≠ 0 := by simpa only [dslope_same] using hd
  have H := (h₁.div h₂ hne).mul hw
  simp only [mul_zero,Function.comp_def] at H
  apply H.congr'
  filter_upwards [eventually_mem_nhdsWithin,h₂.eventually (eventually_ne_nhds hne)] with t ht hh
  change dslope p.R u t ≠ 0 at hh
  rw [dslope_of_ne _ ht.2.ne,slope_def_field,hr,sub_zero] at hh
  have hy : p.R t ≠ 0 := by intro he; simp [he] at hh
  change dslope F u t / dslope p.R u t * (p.R t*w t) = _
  rw [dslope_of_ne _ ht.2.ne,dslope_of_ne _ ht.2.ne,slope_def_field,slope_def_field,hr,hs]
  field_simp [sub_ne_zero.mpr ht.2.ne]
  ring

private theorem outside (F : ChamberAscentRows.Pair p f g l u b)
    (hy : y ∉ Ioo l u) : primitive p f g a u k y=0 := by
  simp [primitive,Branch.factor,F.outside hy,F.rise.outside _ hy,F.fall.outside _ hy]

private theorem cont (F : ChamberAscentRows.Pair p f g l u b) (ha : 0 < a)
    (hr : p.R u=0) (hd : deriv p.R u≠0) :
    ContinuousOn (primitive p f g a u k) (Icc l u) := by
  have hu := F.lo.trans (F.sectionL.trans F.sectionU)
  have ht (x : ℝ) (hx : 0 < x) (h : End p f g l u x) (hxu : x=u ∨ ∃ k, f.Turn l u x k ∧ g.Turn l u x k)
      (hout : x ∉ Ioo l u) : ContinuousAt (primitive p f g a u k) x := by
    have hp : Tendsto (fun y => k*y^(-1-p.q)) (𝓝[Ioo l u] x) (𝓝 (k*x^(-1-p.q))) :=
      ((power (-1-p.q) hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul k
    have hh : Tendsto (fun y => test a u y*E f g y) (𝓝[Ioo l u] x) (𝓝 0) ∧
        Tendsto (f.factor p k) (𝓝[Ioo l u] x) (𝓝 0) ∧ Tendsto (g.factor p k) (𝓝[Ioo l u] x) (𝓝 0) := by
      by_cases hturn : ∃ k, f.Turn l u x k ∧ g.Turn l u x k
      · obtain ⟨_,hf,hg⟩ := hturn
        have he := ((Dtest (u:=u) ha hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
          (hf.common.sub hg.common)
        refine ⟨by simpa only [mul_zero,sub_self] using! he,?_,?_⟩
        · simpa only [zero_mul,mul_zero] using! hp.mul (hf.speed.mul hf.common)
        simpa only [zero_mul,mul_zero] using! hp.mul (hg.speed.mul hg.common)
      have h₀ := hxu.resolve_right hturn
      obtain ⟨hf,hg⟩ := h.resolve_left hturn
      subst x
      have he : Tendsto (fun y => p.R y*E f g y) (𝓝[Ioo l u] u) (𝓝 0) := by
        simpa only [sub_self,E,mul_sub] using! hf.force.sub hg.force
      exact ⟨saddle_limit hu hr hd (Dtest ha hu).differentiableAt (by simp [test]) he,
        by simpa only [mul_zero] using! hp.mul hf.velocity,
        by simpa only [mul_zero] using! hp.mul hg.velocity⟩
    have hi : ContinuousWithinAt (primitive p f g a u k) (Ioo l u) x := by
      unfold ContinuousWithinAt
      rw [outside F hout]
      simpa only [add_zero,sub_self] using! hh.1.add (hh.2.1.sub hh.2.2)
    have ho : ContinuousWithinAt (primitive p f g a u k) (Ioo l u)ᶜ x :=
      continuousWithinAt_const.congr_of_mem (fun _ hy => outside F hy) hout
    simpa only [union_compl_self,continuousWithinAt_univ] using hi.union ho
  intro y hy
  apply ContinuousAt.continuousWithinAt
  rcases hy.1.eq_or_lt with h₁|h₁
  · subst y
    exact ht _ F.lo (Or.inl F.start) (Or.inr F.start) (by simp)
  rcases hy.2.eq_or_lt with h₂|h₂
  · subst y
    exact ht _ hu (F.stop.imp_right And.right) (Or.inl rfl) (by simp)
  exact (variation F ha ⟨h₁,h₂⟩).continuousAt



private theorem weight (F : ChamberAscentRows.Pair p f g l u b) (H : Roots p l u)
    (hq' : p.q < 0) (hc : 0 < p.C)
    (hr : p.R u=0) (hd : deriv p.R u ≠ 0) (ha : 0<a) (ha' : a≤1-2*p.q)
    (hint : IntegrableOn (E f g) (Ioo l u)) :
    0 < ∫ y in Ioi 0, y^(a-1)*E f g y := by
  let P := primitive p f g a u (H.K a H.m)
  let J (t : ℝ) := t^(a-1)*E f g t
  let T (y : ℝ) := ∫ t in l..y, J t
  have h₀ := F.sectionL.trans F.sectionU
  have h₁ := H.ma.trans_lt H.au
  have hp : ContinuousOn P (Icc l u) := cont F ha hr hd
  have H' (y : ℝ) (hy : y ∈ Ioo l u) : ContinuousAt J y :=
    (power (a-1) (F.lo.trans hy.1)).continuousAt.mul
      (((F.rise.motion _ hy).adjoint.fun_sub (F.fall.motion _ hy).adjoint).continuousAt)
  have hj : ContinuousOn J (Ioo l u) := fun y hy => (H' y hy).continuousWithinAt
  have hi : IntervalIntegrable J volume l u := by
    have hk : ContinuousOn (fun y : ℝ => y^(a-1)) (Icc l u) :=
      fun y hy => (power _ (F.lo.trans_le hy.1)).continuousAt.continuousWithinAt
    have hg : IntegrableOn J (Ioo l u) :=
      hint.continuousOn_mul_of_subset hk isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h₀.le).mpr
      (((integrableOn_Icc_iff_integrableOn_Ioo).mpr hg).mono_set Ioc_subset_Icc_self)
  have hT : ContinuousOn T (Icc l u) := by
    rw [←uIcc_of_le h₀.le]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hsec (x y : ℝ) (hx : l ≤ x) (hxy : x<y) (hy : y ≤ u) (hm : H.m ∉ Ioo x y) :
      T x-P x < T y-P y := by
    have hh : StrictMonoOn (fun t => T t-P t) (Icc x y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((hT.sub hp).mono (Icc_subset_Icc hx hy))
      rw [interior_Icc]
      intro t ht
      have ht' := Ioo_subset_Ioo hx hy ht
      have hne : t ≠ H.m := fun he => hm (he ▸ ht)
      have he : t ∈ uIcc l u := by rw [uIcc_of_le h₀.le]; exact Ioo_subset_Icc_self ht'
      have hd₁ : HasDerivAt T (J t) t := intervalIntegral.integral_hasDerivAt_right
        (hi.mono_set (uIcc_subset_uIcc_left he)) (hj.stronglyMeasurableAtFilter isOpen_Ioo t ht') (H' _ ht')
      have hd₂ := variation (k:=H.K a H.m) F ha ht'
      obtain ⟨hP,hN,hf,hg⟩ := F.signs _ ht'
      have hgap := sub_pos.mpr (H.pressure hq' hc ha ha' ht' hne)
      have hsum : 0 < f.H t/f.X t-g.H t/g.X t :=
        sub_pos.mpr ((div_neg_of_pos_of_neg hg hN).trans (div_pos hf hP))
      change 0 < deriv (fun x => T x-primitive p f g a u (H.K a H.m) x) t
      rw [(hd₁.fun_sub hd₂).deriv]
      unfold J
      linarith only [mul_pos hgap hsum]
    exact hh ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy
  have hval := (hsec l H.m le_rfl H.lm h₁.le (by simp)).trans
    (hsec H.m u H.lm.le h₁ le_rfl (by simp))
  dsimp only [T,P] at hval
  rw [intervalIntegral.integral_same,intervalIntegral.integral_of_le h₀.le,integral_Ioc_eq_integral_Ioo,
    outside F (y:=l) (by simp),outside F (y:=u) (by simp),sub_zero,sub_zero] at hval
  have hi : (Ioo l u).indicator J=J := by
    funext y
    by_cases hy : y ∈ Ioo l u
    · exact Set.indicator_of_mem hy _
    simp only [Set.indicator_of_notMem hy,J,F.outside hy,mul_zero]
  change 0 < ∫ y in Ioi 0, J y
  rw [←hi,setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (show Ioo l u ⊆ Ioi 0 from fun _ hy => F.lo.trans hy.1)]
  exact hval


open ChamberLoopBarrier

/-- Integrability of the unnormalized branches, including the
divergent branch at a terminal saddle. -/
theorem branches (V : Bundle p w l u b) :
    IntegrableOn V.f.H (Ioo l u) ∧ IntegrableOn V.g.H (Ioo l u) := by
  let f := V.f
  let g := V.g
  obtain ⟨t,hf,hg⟩ := V.start
  have hF : IntegrableOn f.H (Ioo l u) := by
    apply Branch.integrable V.lo V.sectionL V.sectionU V.rise ⟨_,hf⟩
    rcases V.stop with ⟨t,h,_⟩|⟨_,h,_,k,_⟩
    · exact Or.inl ⟨t,h⟩
    exact Or.inr ⟨h,k⟩
  have hG : IntegrableOn g.H (Ioo l u) := by
    apply Branch.integrable V.lo V.sectionL V.sectionU V.fall ⟨_,hg⟩
    rcases V.stop with ⟨t,_,h⟩|⟨_,_,h,_,k⟩
    · exact Or.inl ⟨t,h⟩
    exact Or.inr ⟨h,k⟩
  exact ⟨hF,hG⟩

/-- The signs hold for the two raw pressures, without any
other orbit or assumption on the shape of a projected return. -/
theorem bundle (V : Bundle p w l u b) (hp : p.saddleRange) (hq : -1/2 < p.q) (hq' : p.q < 0)
    (hc : 0 < p.C) (H : Roots p l u) (hr : p.R u=0) :
    IntegrableOn (mass p.q w) (Ioi 0) ∧ IntegrableOn (first p.q w) (Ioi 0) ∧
    0 < (∫ y in Ioi 0, mass p.q w y) ∧ 0 < (∫ y in Ioi 0, first p.q w y) := by
  let f := V.f
  let g := V.g
  have F := V.pair
  have hd := (H.slope_signs hp hq hc).2.ne'
  obtain ⟨hF,hG⟩ := branches V
  have hi : IntegrableOn (E f g) (Ioo l u) := hF.sub hG
  obtain ⟨hm,hv,_⟩ := smooth_moments (q:=p.q) V.lo hi (fun _ hy => F.outside hy)
  have hw : w = E f g := V.same.symm
  rw [hw]
  refine ⟨hm,hv,?_,?_⟩
  · have he := weight F H hq' hc hr hd (a:= -(2*p.q)) (by linarith only [hq']) (by linarith only []) hi
    refine he.trans_eq ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change 0 < y at hy
    unfold mass r
    dsimp only [f,g]
    rw [Real.rpow_sub_one hy.ne']
  have he := weight F H hq' hc hr hd (a:=1-2*p.q) (by linarith only [hq']) le_rfl hi
  refine he.trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change 0 < y at hy
  unfold first mass r
  dsimp only [f,g]
  rw [show 1-2*p.q-1= -(2*p.q) by ring]
  field_simp

/-- Starting at one actual homoclinic, the projections, four
root signs, negative terminal force slope, integrability, and
both positive masses are derived. -/
theorem physical (c : Homoclinic p) (hq : -1/2 < p.q) (hq' : p.q < 0)
    (hc : 0 < p.C) (ha : 0 ≤ p.α) (hb : 0 < p.β) :
    ∃ hp : p.saddleRange,
      let w := ChamberMassBridge.signed c hp
      IntegrableOn (mass p.q w) (Ioi 0) ∧ IntegrableOn (first p.q w) (Ioi 0) ∧
      0 < (∫ y in Ioi 0, mass p.q w y) ∧ 0 < (∫ y in Ioi 0, first p.q w y) := by
  have hp : p.saddleRange := ⟨c.bottom.trans c.positive,by unfold Params.k; linarith only [hq'],
    hq'.ne,by linarith only [hq]⟩
  obtain ⟨H⟩ := roots (sub_pos.mpr c.positive) (sub_lt_self _ c.bottom)
    (lt_add_of_pos_right _ c.top) hq hq' ha hb c.saddle (ChamberLoopGeometry.bottom c)
  let V := ChamberMassBridge.pack c hp (by linarith only [hq]) (H.slope_signs hp hq hc).1
  exact ⟨hp,bundle V hp hq hq' hc H c.saddle⟩

#print axioms physical

end
end ChamberNegativeMass

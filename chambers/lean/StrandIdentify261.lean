import StrandOffsets261

/-! Identify the continued affine saddle
    families on the local cross-section. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine
namespace Thread.Chart
variable {u v:Site} {T:Thread u} (c:T.Chart) {z:ℝ→Plane} {s:ℝ}
theorem unique_linear {f k:ℝ→ℝ} {a b:ℝ} (hab:a≤b)
    (hd:∀ t∈Icc a b,HasDerivAt f (k t*f t) t) (he:f a=0) (hc:ContinuousOn k (Icc a b)):f b=0:=by
  obtain ⟨M,hM⟩:=(isCompact_Icc.image_of_continuousOn hc).bddAbove
  let P(t:ℝ):=Real.exp (-2*M*t)*(f t)^2
  have h(t:ℝ) (ht:t∈Icc a b):HasDerivAt P (Real.exp (-2*M*t)*2*(k t-M)*f t^2) t:=by
    apply (((hasDerivAt_id' t).const_mul (-2*M)).exp.fun_mul ((hd t ht).fun_pow 2)).congr_deriv
    norm_num;ring
  have hh:AntitoneOn P (Icc a b):=antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t ht=>(h t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(h t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht=>by
      rw [(h t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hM (mem_image_of_mem _ (interior_subset ht)))))
        (sq_nonneg _))
  have hz:=hh (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold P at hz
  rw [he,zero_pow two_ne_zero,mul_zero] at hz
  by_contra hn
  exact (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hn)).not_ge hz
theorem identifies (hm:c.rib (v,v.2.2)=v.2.1) (ht:c.scale (v,v.2)<0)
    (hr:c.Across (v,v.2.2)) (hv:∀ t≤s,c.Across (v,(z t).2))
    (hd:∀ t≤s,HasDerivAt z (vel v.1 (z t)) t) (hl:Tendsto z atBot (𝓝 v.2)):
    (z s).1=c.rib (v,(z s).2):=by
  let f(t:ℝ):=c.gap (v,z t)
  let k(t:ℝ):=c.scale (v,z t)
  have hg(t) (hh:t≤s): HasDerivAt f (k t*f t) t:=c.rate_at ((hv t hh (z t) rfl).1) (hd _ hh)
  have hk(t) (hh:t≤s): ContinuousAt k t:=((hv t hh (z t) rfl).2.comp (hd _ hh).continuousAt)
  obtain ⟨ht',hk'⟩:=hr _ rfl
  have hm':c.gap (v,v.2)=0:=sub_eq_zero.mpr hm.symm
  have hp:ContinuousAt (fun x:Plane=>c.gap (v,x)) v.2:=by
    have hi:ContinuousAt (fun x:Plane=>lower (v,x)) v.2:=by unfold lower;fun_prop
    exact continuousAt_fst.sub (ht'.1.continuousAt.fst.comp (f:=fun x:Plane=>lower (v,x)) (x:=v.2) hi)
  have hf:Tendsto f atBot (𝓝 0):=by rw [←hm'];exact hp.tendsto.comp hl
  have hh:∀ᶠ t in atBot,k t<0 ∧ HasDerivAt f (k t*f t) t:=by
    filter_upwards [(hk'.tendsto.comp hl).eventually_lt_const ht,eventually_le_atBot s] with t ht hs
    exact ⟨ht,hg _ hs⟩
  obtain ⟨a,ha,hz⟩:=((eventually_le_atBot s).and (decaying hf hh)).exists
  have hh:=unique_linear ha (fun t ht=>hg t ht.2) hz (fun t ht=>(hk t ht.2).continuousWithinAt)
  exact sub_eq_zero.mp hh
end Thread.Chart

namespace Fan.Band
variable {u v:Site} {b:Fan u} {κ N l:ℝ} (h:b.Band κ N v l)
include h
theorem left_rate:b.r.scale (v,v.2)<0:=by
  have hp:=h.ranges (x:=v.2) (right_mem_Icc.mpr h.high.le) h.zeros.1.ge h.zeros.2.ge
  have he:b.a (v,v.2)<0:=by linarith only [hp.1,h.pos]
  exact neg_of_mul_neg_right he (Wheel.up_pos _).le
theorem right_rate:b.l.scale (flip v,v.2)<0:=by
  have hp:=h.ranges (x:=v.2) (right_mem_Icc.mpr h.high.le) h.zeros.1.ge h.zeros.2.ge
  have he:0<b.g (v,v.2):=by linarith only [hp.1,hp.2.1,h.pos]
  exact neg_of_mul_neg_right (neg_pos.mp he) (Wheel.up_pos _).le
end Fan.Band
end Chambers.Strand
import CoveSlow261

/-! At the expanding saddle end a weighted positive
    combination of the two distances decays exponentially.
    No eigenvector limit is required. -/
open Set Filter Topology
open ChamberAffineAct
open ChamberAffineSmall (H P)
open ChamberAffineMotion (X Y aux)
noncomputable section
namespace ChamberAffineSlow
variable {r K:ℝ}
private theorem exp_decay {s L : ℝ → ℝ} {g : ℝ} (hg : g < 0)
    (sp : ∀ t, 0 < s t) (ds : ∀ t, HasDerivAt s (L t*s t) t)
    (hL : Tendsto L atTop (𝓝 g)) : Tendsto s atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (show g<g/2 by linarith)))
  let f (t : ℝ) := Real.log (s t) - g/2*t
  have df (t) : HasDerivAt f (L t-g/2) t := by
    apply (((ds t).log (sp t).ne').sub ((hasDerivAt_id' t).const_mul (g/2))).congr_deriv
    rw [mul_div_cancel_right₀ _ (sp t).ne',mul_one]
  have dec : StrictAntiOn f (Ici d) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun t _ => (df t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(df t).deriv]
    exact sub_neg.mpr (hd t (interior_subset ht))
  have hlog : Tendsto (fun t => Real.log (s t)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_gt_atTop d, eventually_ge_atTop ((b-f d)/(g/2))] with t ht hv
    have hw := dec (le_refl d) ht.le ht
    change Real.log (s t)-g/2*t < f d at hw
    have := (div_le_iff_of_neg (show g/2<0 by linarith)).mp hv
    linarith
  simpa only [Function.comp_def,Real.exp_log (sp _)] using Real.tendsto_exp_atBot.comp hlog


theorem backward_decay {s D:ℝ→ℝ} {q:ℝ} (hq:0<q) (hd:∀ t,HasDerivAt s (D t) t)
    (hp:∀ᶠ t in atBot,0<s t ∧ q*s t≤D t):Tendsto s atBot (𝓝 0):=by
  obtain ⟨b,hb⟩:=eventually_atBot.mp hp
  let f(t:ℝ):=Real.log (s t)-q*t
  have df (t) (ht:t≤b):HasDerivAt f (D t/s t-q) t:=by
    simpa only [mul_one] using ((hd t).log (hb t ht).1.ne').fun_sub ((hasDerivAt_id' t).const_mul q)
  have hi:MonotoneOn f (Iic b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _) (fun t ht=>(df t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(df t (show t∈Iic b from interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht':t≤b:=show t∈Iic b from interior_subset ht
    rw [(df t ht').deriv,sub_nonneg,le_div_iff₀ (hb _ ht').1]
    exact (hb _ ht').2
  have he:Tendsto (fun t=>Real.log (s t)) atBot atBot:=by
    refine tendsto_atBot.mpr fun u=>?_
    filter_upwards [eventually_le_atBot b,eventually_le_atBot ((u-f b)/q)] with t ht hv
    have he:=hi ht (show b≤b from le_rfl) ht
    change Real.log (s t)-q*t≤f b at he
    linarith only [he,(le_div_iff₀ hq).mp hv]
  apply (Real.tendsto_exp_atBot.comp he).congr'
  filter_upwards [hp] with t ht using Real.exp_log ht.1

namespace Arc
variable (a:Arc r K) {q:ℝ}
theorem positive_trace (hr:Range r):0<Pz r 1:=by
  have hp:=hr.pos
  have hd:=hr.den
  have he:0<1-r:=by linarith only [hd]
  unfold Pz ChamberHermite.S ChamberHermite.a ChamberHermite.B ChamberHermite.D
  positivity
theorem inbound (e:a.Ray atTop q):Tendsto a.w atTop (𝓝 0):=
  exp_decay (mul_neg_of_pos_of_neg e.wp (neg_neg_of_pos (positive_trace a.range))) a.wp a.dw (e.kr.mul (a.trend e))
theorem slope (e:a.Ray atBot q):∀ᶠ t in atBot,0≤a.g t:=by
  have hp:=div_pos e.vp (add_pos one_pos a.range.pos)
  obtain ⟨b,hb⟩:=eventually_atBot.mp ((a.speed e).eventually_const_lt hp)
  have hg:StrictMonoOn a.g (Iic b):=by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) (fun t _=>(a.dg t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(a.dg t).deriv]
    exact mul_pos (mul_pos (a.kp _) (hb _ (show t∈Iic b from interior_subset ht))) (a.positive _)
  have he:Tendsto a.g atBot (𝓝 0):=by unfold g;simpa only [sub_self] using e.vr.const_sub (vS r K)
  filter_upwards [eventually_le_atBot b] with t ht
  exact le_of_tendsto he ((eventually_lt_atBot t).mono fun _ hu=>(hg (hu.le.trans ht) ht hu).le)
def M (r:ℝ):=Pz r 1+1
def size (t:ℝ):=a.w t*(M r*a.f t+a.g t)
def outer (t:ℝ):=a.κ t*(M r*(a.rate t+a.quotient t)+a.pole t)
def inner (t:ℝ):=a.κ t*(M r+a.rate t)
theorem ds (t:ℝ):HasDerivAt a.size (a.w t*(a.outer t*a.f t+a.inner t*a.g t)) t:=by
  refine ((a.dw t).fun_mul (((a.df t).const_mul (M r)).fun_add (a.dg t))).congr_deriv ?_
  unfold outer inner rate;ring
theorem outlet (e:a.Ray atBot q):Tendsto a.size atBot (𝓝 0):=by
  have hm:0<M r:=add_pos (positive_trace a.range) one_pos
  let p:=vS r K/(1+r)
  have hp:0<p:=div_pos e.vp (add_pos one_pos a.range.pos)
  obtain ⟨ε,he,hε⟩:=exists_between (lt_min (div_pos (mul_pos e.wp hp) hm) e.wp)
  have hh:Tendsto a.outer atBot (𝓝 (q*p)):=by
    have ht:=e.kr.mul ((((a.trend e).add (a.balance e)).const_mul (M r)).add (a.speed e))
    rwa [neg_add_cancel,mul_zero,zero_add] at ht
  have hi:Tendsto a.inner atBot (𝓝 q):=by
    have ht:=e.kr.mul ((a.trend e).const_add (M r))
    rwa [show M r+ -Pz r 1=1 by unfold M;ring,mul_one] at ht
  apply backward_decay he a.ds
  filter_upwards [hh.eventually_const_lt ((lt_div_iff₀ hm).mp (hε.trans_le (min_le_left ..))),
    hi.eventually_const_lt (hε.trans_le (min_le_right ..)),a.slope e] with t hh hi hg
  have hw:=a.wp t
  have hf:=a.positive t
  unfold size
  refine ⟨by positivity,?_⟩
  rw [mul_left_comm ε]
  gcongr
  linarith only [mul_le_mul_of_nonneg_right hh.le hf.le,mul_le_mul_of_nonneg_right hi.le hg]
theorem outbound (e:a.Ray atBot q):Tendsto (fun t=>a.w t*a.f t) atBot (𝓝 0) ∧
    Tendsto (fun t=>a.w t*a.g t) atBot (𝓝 0):=by
  have hm:1<M r:=lt_add_of_pos_left _ (positive_trace a.range)
  have he:=a.outlet e
  have h₁(t:ℝ):0≤a.w t*a.f t:=(mul_pos (a.wp t) (a.positive t)).le
  have h₂:∀ᶠ t in atBot,0≤a.w t*a.g t:=(a.slope e).mono fun _ h=>mul_nonneg (a.wp _).le h
  refine ⟨squeeze_zero' (.of_forall h₁) ?_ he,squeeze_zero' h₂ ?_ he⟩
  all_goals filter_upwards [h₂] with t ht; unfold size;linarith only [h₁ t,ht,le_mul_of_one_le_left (h₁ t) hm.le]
end Arc
end ChamberAffineSlow

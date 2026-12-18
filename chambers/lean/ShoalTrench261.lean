import ShoalGround261

/-! A negative-side regular orbit cannot turn
    below −1. Any recurrent lower arc lies
    above that ordinate. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
variable {g:ℝ→Plane}
def Y (g:ℝ→Plane) (t:ℝ):=(g t).2
def transverse (p:Params) (w:Plane):=w.1+p.A*p.t/w.2
theorem vertical (p:Params) {w:Plane} (hy:w.2≠0):(p.field.eval w).2=w.2*transverse p w:=by
  rw [Params.field_eval];unfold transverse Params.t;dsimp only
  rw [div_eq_mul_inv];field_simp
theorem equation (hq:0<p.q) {w:Plane} (hy:w.2≠0):
    (p.field.eval w).1-p.A*p.t*transverse p w/w.2=p.q*transverse p w^2+p.h w.2*transverse p w+p.R w.2:=by
  rw [Params.field_eval,Params.R_expand _ hy]
  dsimp only
  unfold transverse Params.h Params.t
  field_simp;ring
theorem damping (ha:0<p.A) (hy:y∈Ioo (-1) 0):0<p.h y:=
  div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr (hy.2.trans ha)) (by linarith only [hy.1])) hy.2

structure Trench (p:Params) (g:ℝ→Plane):Prop where
  high:High p
  ode:p.field.Solution g
  low:∀ t,Y g t<0
namespace Trench
variable (h:Trench p g)
include h
theorem cont:Continuous g:=continuous_iff_continuousAt.mpr fun t=>(h.ode t).continuousAt
theorem ordinate (t:ℝ):HasDerivAt (Y g) (Y g t*transverse p (g t)) t:=by
  have hh:HasDerivAt (Y g) (p.field.eval (g t)).2 t:=(h.ode t).snd
  exact hh.congr_deriv (vertical _ (h.low t).ne)
theorem speed (t:ℝ):HasDerivAt (transverse p ∘ g) (p.q*transverse p (g t)^2+p.h (Y g t)*transverse p (g t)+p.R (Y g t)) t:=by
  have hn:(g t).2≠0:=(h.low t).ne
  have hh:HasDerivAt (fun u:ℝ=>(g u).1) (p.field.eval (g t)).1 t:=(h.ode t).fst
  refine (hh.fun_add ((hasDerivAt_const t (p.A*p.t)).fun_div (h.ordinate t) hn)).congr_deriv ?_
  have he:=equation (w:=g t) h.high.mode.2.2.1 hn
  unfold Y;rw [←he];field_simp;ring
theorem min {t:ℝ} (hm:IsLocalMin (Y g) t): -1<Y g t:=by
  by_contra! he
  have hp:=h.high.low he
  have h₀:transverse p (g t)=0:=(mul_eq_zero.mp (hm.hasDerivAt_eq_zero (h.ordinate t))).resolve_left (h.low t).ne
  have hd:deriv (Y g)=fun t=>Y g t*transverse p (g t):=funext fun t=>(h.ordinate t).deriv
  have hh:deriv (deriv (Y g)) t<0:=by
    have hh:=((h.ordinate t).fun_mul (h.speed t)).deriv
    rw [hd]
    simp only [comp_apply,h₀,mul_zero,zero_pow (by norm_num:2≠0),zero_add] at hh
    exact hh.trans_lt (mul_neg_of_neg_of_pos (h.low t) hp)
  have hn:=isLocalMax_of_deriv_deriv_neg hh hm.deriv_eq_zero (h.ordinate t).continuousAt
  have he:Y g =ᶠ[𝓝 t] (fun _ => Y g t):=(hn.and hm).mono fun _ h=>le_antisymm h.1 h.2
  exact hh.ne (by simpa using he.deriv.deriv_eq)

theorem periodic {T:ℝ} (hT:0<T) (hp:Periodic g T):∃ b<0,∀ t,Y g t∈Ioc (-1) b:=by
  have hc:Continuous (Y g):=h.cont.snd
  have he:Periodic (Y g) T:=fun t=>congrArg Prod.snd (hp t)
  have hk:=he.compact_of_continuous hT.ne' hc
  obtain ⟨_,⟨s,rfl⟩,hs⟩:=hk.exists_isLeast (range_nonempty _)
  obtain ⟨_,⟨t,rfl⟩,ht⟩:=hk.exists_isGreatest (range_nonempty _)
  have hh:=h.min (.of_forall (fun u=>hs (mem_range_self u)))
  exact ⟨Y g t,h.low t,fun u=>⟨hh.trans_le (hs (mem_range_self u)),ht (mem_range_self u)⟩⟩

theorem ends (hm:m.2∈Ioo (-1) 0) (hl:Tendsto g atBot (𝓝 m)) (hr:Tendsto g atTop (𝓝 m)):
    ∃ b∈Ico m.2 0,∀ t,Y g t∈Ioc (-1) b:=by
  obtain ⟨q,hq,hq'⟩:=exists_between hm.2
  have hc:Continuous (Y g):=h.cont.snd
  have hp:∀ᶠ z:Plane in 𝓝 m,z.2∈Ioo (-1) q:=continuousAt_snd.eventually_mem (Ioo_mem_nhds hm.1 hq)
  obtain ⟨l,hl⟩:=eventually_atBot.mp (hl.eventually hp)
  obtain ⟨r,hr⟩:=eventually_atTop.mp (hr.eventually hp)
  let R:=max l r
  have hn:(Icc l R).Nonempty:=nonempty_Icc.mpr (le_max_left ..)
  obtain ⟨s,hs,hs'⟩:=isCompact_Icc.exists_isMinOn hn hc.continuousOn
  obtain ⟨t,_,ht⟩:=isCompact_Icc.exists_isMaxOn hn hc.continuousOn
  have hh: -1<Y g s:=by
    rcases hs.1.eq_or_lt with h₁|h₁
    · exact (hl s h₁.ge).1
    rcases hs.2.eq_or_lt with h₂|h₂
    · exact (hr s ((le_max_right ..).trans h₂.ge)).1
    exact h.min (hs'.isLocalMin (Icc_mem_nhds h₁ h₂))
  refine ⟨max q (Y g t),⟨hq.le.trans (le_max_left ..),max_lt hq' (h.low t)⟩,fun u=>?_⟩
  rcases le_total u l with hu|hu
  · exact ⟨(hl _ hu).1,(hl _ hu).2.le.trans (le_max_left ..)⟩
  rcases le_total u R with hv|hv
  · exact ⟨hh.trans_le (hs' ⟨hu,hv⟩),(ht ⟨hu,hv⟩).trans (le_max_right ..)⟩
  have hp:=hr _ ((le_max_right ..).trans hv)
  exact ⟨hp.1,hp.2.le.trans (le_max_left ..)⟩
end Trench
end Chambers.Sct.Jump.Shoal

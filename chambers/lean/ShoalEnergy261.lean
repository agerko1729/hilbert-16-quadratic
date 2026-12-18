import ShoalTrench261

/-! Strict energy gain on the opposite side
    excludes recurrence and return to a saddle. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
def raw (p:Params) (y:ℝ):=2*(-y)^(-2*p.q)/y*p.R y
def pot (p:Params) (b y:ℝ):=∫ t in (0:ℝ)..y,raw p (min b t)
theorem pot_rate {b y:ℝ} (hb:b<0) (hy:y≤b):HasDerivAt (pot p b) (raw p y) y:=by
  have hc:Continuous (fun x:ℝ=>raw p (min b x)):=by
    rw [continuous_iff_continuousAt]
    intro x
    have hi:min b x<0:=(min_le_left ..).trans_lt hb
    have hu:ContinuousAt (raw p) (min b x):=by
      have ho:ContinuousAt p.R (min b x):=(slope_deriv p hi.ne).continuousAt
      have ht:= (Real.hasDerivAt_rpow_const (p:= -2*p.q) (.inl (neg_ne_zero.mpr hi.ne))).continuousAt.comp (f:=fun z:ℝ=> -z) (x:=min b x) continuousAt_id.neg
      exact ((continuousAt_const.mul ht).div continuousAt_id hi.ne).mul ho
    exact hu.comp (f:=fun x:ℝ=>min b x) (continuous_const.min continuous_id).continuousAt
  have he:HasDerivAt (pot p b) (raw p (min b y)) y:=intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rwa [min_eq_right hy] at he
def energy (p:Params) (b:ℝ) (z:Plane):=transverse p z^2*(-z.2)^(-2*p.q)-pot p b z.2
theorem regular {w:Plane} {b:ℝ} (hb:b<0) (hy:w.2≤b):ContinuousAt (energy p b) w:=by
  have hh:=hy.trans_lt hb
  have hu:ContinuousAt (transverse p) w:=by unfold transverse;fun_prop (disch:=exact hh.ne)
  have he:ContinuousAt (fun z:Plane=>(-z.2)^(-2*p.q)) w:=
    (Real.hasDerivAt_rpow_const (p:= -2*p.q) (.inl (neg_ne_zero.mpr hh.ne))).continuousAt.comp (f:=fun z:Plane=> -z.2) continuousAt_snd.neg
  exact ((hu.pow 2).mul he).sub ((pot_rate hb hy).continuousAt.comp (f:=Prod.snd) continuousAt_snd)


def grad (p:Params) (w:Plane):=2*(-w.2)^(-2*p.q)*p.h w.2*transverse p w^2

namespace Trench
variable {b:ℝ} {g:ℝ→Plane}
variable (h:Trench p g) (hb:b<0) (hu:∀t,Y g t∈Ioc (-1) b)
include h hb hu
theorem rate (t:ℝ):HasDerivAt (energy p b ∘ g) (grad p (g t)) t:=by
  have hy:0< -Y g t:=neg_pos.mpr (h.low t)
  have hs:=h.ordinate t
  have ha:=(Real.hasDerivAt_rpow_const (p:= -2*p.q) (.inl hy.ne')).comp (h:=fun s:ℝ=> -Y g s) t hs.fun_neg
  have hc:= (pot_rate (p:=p) hb (hu t).2).comp _ hs
  refine ((((h.speed t).pow 2).fun_mul ha).fun_sub hc).congr_deriv ?_
  simp only [comp_apply,Pi.pow_apply,raw,grad,Real.rpow_sub hy,Real.rpow_one]
  have hn:=(h.low t).ne
  unfold Y at *
  field_simp;ring

omit hb in
theorem base_pos (t:ℝ):0<2*(-(g t).2)^(-2*p.q)*p.h (g t).2:=
  mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (neg_pos.mpr (h.low t)) _))
    (damping h.high.mode.1 ⟨(hu t).1,h.low t⟩)
theorem rising:Monotone (energy p b ∘ g):=by
  apply monotone_of_deriv_nonneg (fun t=>(h.rate hb hu t).differentiableAt)
  intro t
  rw [(h.rate hb hu t).deriv]
  exact mul_nonneg (h.base_pos hu t).le (sq_nonneg _)

theorem stopped (he:∀t,energy p b (g t)=energy p b (g 0)):∀t,g t=g 0:=by
  have hf:energy p b ∘ g=fun _=>energy p b (g 0):=funext he
  have hz (t:ℝ):transverse p (g t)=0:=by
    have hh:=h.rate hb hu t
    rw [hf] at hh
    have hq:=hh.unique (hasDerivAt_const t _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hq).resolve_left (h.base_pos hu t).ne')
  have hy (t:ℝ):deriv (Y g) t=0:=by rw [(h.ordinate t).deriv,hz t,mul_zero]
  intro t
  have hh:(g t).2=(g 0).2:=is_const_of_deriv_eq_zero (fun u=>(h.ordinate u).differentiableAt) hy t 0
  refine Prod.ext ?_ hh
  have hx:=hz t
  have ha:=hz 0
  unfold transverse at hx ha
  rw [hh] at hx
  linarith only [hx,ha]

omit hb hu in
theorem closed {T:ℝ} (hT:0<T) (hp:Periodic g T):∀t,g t=g 0:=by
  obtain ⟨b,hb,hu⟩:=h.periodic hT hp
  have hh:=h.rising hb hu
  apply h.stopped hb hu
  intro t
  obtain ⟨s,hs,he⟩:=hp.exists_mem_Ioc hT t 0
  have he' : g (0+T)=g 0:=hp 0
  have h₁:=hh hs.1.le
  have h₂:=hh hs.2
  simp only [comp_apply,he'] at h₁ h₂
  rw [he]
  exact le_antisymm h₂ h₁
omit hb hu in
theorem loop (hm:m.2∈Ioo (-1) 0) (hl:Tendsto g atBot (𝓝 m)) (hr:Tendsto g atTop (𝓝 m)):
    ∀t,g t=g 0:=by
  obtain ⟨b,⟨hb,hb'⟩,hu⟩:=h.ends hm hl hr
  have hh:=h.rising hb' hu
  have he:ContinuousAt (energy p b) m:=regular hb' hb
  have hv (t:ℝ):energy p b (g t)=energy p b m:=
    le_antisymm (ge_of_tendsto (he.tendsto.comp hr) ((eventually_ge_atTop t).mono fun s hs=>hh hs))
      (le_of_tendsto (he.tendsto.comp hl) ((eventually_le_atBot t).mono fun s hs=>hh hs))
  exact h.stopped hb' hu fun t=>(hv t).trans (hv 0).symm
end Trench
end Chambers.Sct.Jump.Shoal

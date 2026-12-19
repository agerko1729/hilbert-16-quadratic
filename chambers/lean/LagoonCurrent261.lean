import LagoonRatio261

/-! The sum and translated product of the two residual roots
    are smooth even when a double equilibrium is approached. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Sec
variable (c:Sec)
def speed:=1-c.T*c.z'
def rp:= -c.r^2*c.α*c.speed/(c.P*(1+c.α^2))
def sumAt (t:ℝ):=((1+c.q)*(1+c.root t)-c.root t*(c.U t/c.Z t))/c.q
def prodAt(t:ℝ):=(1-c.root t)/(c.q*(c.Z t)^2)
def gapAt(t:ℝ):=(c.sumAt t-2)^2-4*c.prodAt t
def sp:=((1+c.q-c.T)*c.rp-c.r*c.speed/c.α)/c.q
def jp:=(-c.rp-2*c.z'*(1-c.r)/c.α)/(c.q*c.α^2)
def Roots (i w:ℝ):=c.q*c.α^2*(i-1)*(w-1)=1-c.r ∧
  c.d*c.r=c.α*((1+c.q)*(1+c.r)-c.q*(i+w))
theorem equal_speed (h:c.α≠0):c.T=c.d/c.α:=by rw [trace,mul_div_cancel_left₀ _ h]
variable {c}
theorem Live.gait (h:c.Live) (hp:0<c.P) (hd:0≤c.d):0<c.speed:=by
  have he:c.T*c.z'= -(c.d*c.r*c.ω)/(c.P*(1-c.r)^2):=by
    rw [equal_speed _ h.na];unfold z' α m;field_simp [h.1.ne',h.2.2.ne',sub_ne_zero.mpr h.2.1.symm]
  have h₁:=h.1;have h₂:=h.2.2
  rw [speed,he]
  have hj:=div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0≤c.d*c.r*c.ω by positivity))
    (show 0≤c.P*(1-c.r)^2 by positivity)
  linarith only [hj]
variable (h:c.Live) (hp:c.P≠0)
include h hp
theorem Live.r0:c.root 0=c.r:=congrArg Sec.r (h.bend0 hp)
theorem Live.m0:c.mn 0=c.m:=by rw [mn,c.v0 hp,c.z0,idx];field_simp
theorem Live.dr:HasDerivAt c.root c.rp 0:=by
  have hj:1+c.mn 0=1/c.r:=by rw [h.m0 hp];unfold m;field_simp [h.1.ne'];ring
  have hm:=((h.dv hp).neg.fun_div ((c.dz.fun_pow 2).const_add 1) (by positivity)).const_add 1
  change HasDerivAt (fun t=>1+c.mn t) _ 0 at hm
  refine ((hasDerivAt_const 0 (1:ℝ)).fun_div hm (by rw [hj];exact one_div_ne_zero h.1.ne')).congr_deriv ?_
  simp only [zero_mul,zero_sub,one_mul,Pi.neg_apply,c.z0,c.v0 hp,hj]
  unfold rp speed idx l'
  rw [trace]
  unfold z'
  field_simp [h.nm,h.1.ne']
  ring
theorem Live.ds:HasDerivAt c.sumAt c.sp 0:=by
  have hd:HasDerivAt (fun t=>c.U t/c.Z t) (c.speed/c.α) 0:=by
    refine ((h.du hp).fun_div c.dz (c.z0.trans_ne h.na)).congr_deriv ?_
    rw [c.z0,c.u0,trace];unfold speed;field_simp [h.na]
  refine (((((h.dr hp).const_add 1).const_mul (1+c.q)).fun_sub ((h.dr hp).fun_mul hd)).div_const c.q).congr_deriv ?_
  simp only [h.r0 hp,c.u0,c.z0,←c.equal_speed h.na];unfold sp;ring
theorem Live.dj (hq:c.q≠0):HasDerivAt c.prodAt c.jp 0:=by
  refine (((h.dr hp).const_sub 1).fun_div ((c.dz.fun_pow 2).const_mul c.q) (by rw [c.z0];exact mul_ne_zero hq (pow_ne_zero _ h.na))).congr_deriv ?_
  simp only [h.r0 hp,c.z0];unfold jp;field_simp [h.na];ring
theorem Roots.take {e:Sec} {i w:ℝ} (hc:e.Roots i w) (he:e.Live) (hk:c.Fiber e)
    (hz:c.Z t=e.α) (hq:c.q≠0):c.sumAt t=i+w ∧ c.prodAt t=(i-1)*(w-1):=by
  have hr:c.root t=e.r:=congrArg Sec.r (hk.bend_eq hp hz he)
  have hd:c.U t=e.d:=congrArg Base.d (hk.agree hp hz).1
  have ht:e.q≠0:=hk.1.trans_ne hq
  rw [sumAt,prodAt,hz,hr,hd,←hk.1]
  constructor
  · field_simp [he.na];linarith only [hc.2]
  exact (div_eq_iff (mul_ne_zero ht (pow_ne_zero _ he.na))).mpr (by linarith only [hc.1])
end Lagoon.Sec
namespace Sheet.Site
theorem roots {a:Sheet} {r i:ℝ} (h:a.Site r i):(a.arm r).Roots i a.w:=⟨h.axis,h.saddle_rate⟩
end Sheet.Site
end Chambers.Sct.Inlet

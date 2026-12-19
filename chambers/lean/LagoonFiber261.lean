import LagoonStreak261

/-! The square-preserving arcs are precisely local fibers of
    the index and two elementary first integrals. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Sec
variable (c e:Sec)
def Fiber:=e.q=c.q ∧ e.κ=c.κ ∧ e.I=c.I
def time:=(e.α-c.α)/c.z'
theorem self:c.Fiber c:=⟨rfl,rfl,rfl⟩
theorem time0:c.time c=0:=by simp [time]
variable {c e:Sec}
theorem Fiber.reverse (ht:c.Fiber e):e.Fiber c:=⟨ht.1.symm,ht.2.1.symm,ht.2.2.symm⟩
theorem Fiber.trans {k:Sec} (ht:c.Fiber e) (he:e.Fiber k):c.Fiber k:=⟨he.1.trans ht.1,he.2.1.trans ht.2.1,he.2.2.trans ht.2.2⟩
theorem Live.z_vel (h:c.Live) (hp:c.P≠0):c.z'≠0:=div_ne_zero (by norm_num) (mul_ne_zero hp h.nm)
theorem Live.tz (h:c.Live) (hp:c.P≠0) (e:Sec):c.Z (c.time e)=e.α:=by
  rw [Z,time,div_mul_cancel₀ _ (h.z_vel hp)];ring
theorem Fiber.agree (ht:c.Fiber e) (hp:c.P≠0) (hz:c.Z t=e.α):c.arc t=e.model ∧ c.V t=e.idx:=by
  have he:c.U t=e.d:=by rw [U,hz,←ht.2.1,←ht.2.2,I,div_mul_cancel₀ _ (by positivity),add_sub_cancel_right]
  have hh:e.P=c.P:=by unfold P;rw [ht.1]
  have hv:c.V t=e.idx:=by rw [V,hz,he,←ht.2.1,e.key,hh];field_simp;ring
  have hb:c.bn t=e.B:=by rw [bn,hz,he,hv,←ht.1];rfl
  have ha:c.an t=e.A:=by rw [an,hb,←ht.2.1];unfold κ Glide.K model Base.a Base.b;ring
  refine ⟨?_,hv⟩
  rw [arc,hn,ha,hb,he,hz,hv,←ht.1];unfold model C;rw [add_comm e.d]
theorem Fiber.bend_eq (ht:c.Fiber e) (hp:c.P≠0) (hz:c.Z t=e.α) (hh:e.Live):c.bend t=e:=by
  obtain ⟨hv,he⟩:=ht.agree hp hz
  have hd:c.U t=e.d:=congrArg Base.d hv
  have hm:c.mn t=e.m:=by rw [mn,hz,he,idx];field_simp
  have hr:c.root t=e.r:=by rw [root,hm,m];field_simp [hh.1.ne'];ring
  have h1:(1-e.r)/e.α=e.ω:=(div_eq_iff hh.na).mpr (by linarith only [hh.radii])
  have hb:e.r*(e.d/e.α-c.P)=e.β:=by
    unfold d P;rw [←ht.1];field_simp [hh.na,hh.1.ne'];ring
  rw [bend,hz,hr,hd,h1,hb,←ht.1];rfl
theorem Live.bend0 (h:c.Live) (hp:c.P≠0):c.bend 0=c:=c.self.bend_eq hp c.z0 h
theorem Live.ct (h:c.Live) (e:Sec):ContinuousAt e.time c:=by
  have hw:=h.2.2.ne'
  unfold time α r ω at *;fun_prop
theorem Live.bend_cont (h:c.Live) (hp:c.P≠0):ContinuousAt c.bend 0:=by
  have hr:c.root 0=c.r:=congrArg Sec.r (h.bend0 hp)
  have hn:1+c.mn 0≠0:=by intro e;rw [root,e,div_zero] at hr;exact h.1.ne hr
  have hz:=c.z0.trans_ne h.na
  have hv:1+(c.Z 0)^2≠0:=by positivity
  have ha:=c.dz.continuousAt
  have hu:=(h.du hp).continuousAt
  have hb:=(h.dv hp).continuousAt
  have hm:ContinuousAt c.mn 0:=by unfold mn;fun_prop
  have hq:ContinuousAt c.root 0:=by unfold root;fun_prop
  unfold bend;fun_prop
theorem Live.stays (h:c.Live):∀ᶠ e in 𝓝 c,e.Live:=by
  have hr:Continuous r:=by unfold r;fun_prop
  have hw:Continuous ω:=by unfold ω;fun_prop
  exact (hr.continuousAt.eventually_const_lt h.1).and ((hr.continuousAt.eventually_ne h.2.1).and (hw.continuousAt.eventually_const_lt h.2.2))
theorem Live.partner (h:c.Live) (hp:c.P≠0):∀ᶠ t in 𝓝 (0:ℝ),(c.bend t).Live ∧ c.Fiber (c.bend t) ∧ (c.bend t).model=c.arc t:=by
  have he:Tendsto c.bend (𝓝 0) (𝓝 c):=by simpa only [h.bend0 hp] using (h.bend_cont hp).tendsto
  filter_upwards [he.eventually h.stays,c.dz.continuousAt.eventually_ne (c.z0.trans_ne h.na)] with t hh hn
  let e:=c.bend t
  have hr:e.r=1/(1+c.mn t):=rfl
  have hl:1+c.mn t≠0:=by intro hv;rw [hv,div_zero] at hr;exact hh.1.ne' hr
  have hm:e.m=c.mn t:=by rw [m,hr];field_simp;ring
  have hq:e.q=c.q:=rfl
  have hQ:e.P=c.P:=rfl
  have hω:e.ω=(1-e.r)/c.Z t:=rfl
  have hz:e.α=c.Z t:=by
    have hv:1-e.r≠0:=sub_ne_zero.mpr hh.2.1.symm
    rw [α,hω];field_simp
  have hv:e.idx=c.V t:=by rw [idx,hz,hm,mn];field_simp
  have hd:e.d=c.U t:=by
    have hr:e.r≠0:=hh.1.ne'
    rw [trace,T,hz,hQ,show e.β=e.r*(c.U t/c.Z t-c.P) from rfl];field_simp;ring
  have hk:e.κ=c.κ:=by rw [key,hz,hd,hv,hQ,V];field_simp;ring
  have hi:e.I=c.I:=by
    rw [I,hz,hd,hk,U,sub_add_cancel,mul_div_cancel_right₀ _ (by positivity)]
  have hf:c.Fiber e:=⟨hq,hk,hi⟩
  exact ⟨hh,hf,(hf.agree hp hz.symm).1.symm⟩
end Lagoon.Sec
end Chambers.Sct.Inlet

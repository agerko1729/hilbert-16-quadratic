import BeaconSector261
import StrandLink261

open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Fresh
open FourCycles
open BeaconForce (Column Family move orbit clock clock_cont)
open Period (span weight span_eq cyclic)
variable {p:Params} {Γ:Orbit} {c:ChamberRight.Homoclinic p} {P:ℝ→ℝ} {r₀ s T:ℝ}
  {u:ChamberLoopGeometry.Data Γ c} {X:Column}
open Confinement
variable {M:ℝ→Plane} {x:ℝ}
theorem integral (g:Family p u.L.z X (Icc s (s+T))) (hT:T=span u)
    (hr:ReturnAt p.field Γ P r₀) (hn:deriv P r₀=1):
    orbit u X=weight u s*ChamberTimeIntegral.det (g.column (s+T)-g.column s) (p.field.eval (u.L.z s)):=by
  have hc:Periodic u.L.z T:=by rw [hT];exact u.d.periodic
  have hw:Periodic (weight u) T:=by rw [hT];exact cyclic u hr hn
  have hz:Periodic (clock p u.L.z u.d.a X) T:=by
    intro t
    have hh:=hw t
    unfold weight at hh
    simp only [clock,hh,hc t]
  have ht:s≤s+T:=by rw [hT];exact le_add_of_nonneg_right (sub_nonneg.mpr (u.d.ab.trans u.d.bc).le)
  have hh:=hz.intervalIntegral_add_eq u.d.a s
  rw [show u.d.a+T=u.d.c by rw [hT];unfold span;ring] at hh
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t hu=>BeaconForce.primitive u.L.ode (g.variation t (by rwa [uIcc_of_le ht] at hu)) u.d.a)
    ((clock_cont u.L.ode u.d.a X).intervalIntegrable s (s+T))
  have hh':=hw s
  unfold weight at hh'
  rw [orbit,hh,he]
  simp only [ChamberEndpointVariation.prim,hh',hc s,weight,ChamberTimeIntegral.det,Prod.fst_sub,Prod.snd_sub]
  ring

def radius (p:Params) (M:ℝ→Plane) (X:Column) (x t:ℝ):=Confinement.delta (move p X t).field (M t) x
structure Motion (u:ChamberLoopGeometry.Data Γ c) (M:ℝ→Plane) (X:Column) (s T x:ℝ) where
  duration:T=span u
  g:Family p u.L.z X (Icc s (s+T))
  time:ℝ→ℝ
  same:time 0=s+T
  regular:DifferentiableAt ℝ time 0
  difference:∀ᶠ t in 𝓝 (0:ℝ),g.f (t,time t)-g.f (t,s)=(radius p M X x t,0)

theorem build (hs:u.L.z s=launch (M 0) x) (ha:ContDiffAt ℝ 2 M 0)
    (hz:p.field.eval (M 0)=0) (hh:HasRay p.field (M 0) x) (he:rayReturn p.field (M 0) x=x) (X:Column) :
    ∃ T,Nonempty (Motion u M X s T x):=by
  obtain ⟨T,hT,b,H,h₀,h₁,hno,hf⟩:=hh.chart hz
  let A(t:ℝ):Flow.Data×ℝ:=((Flow.coefficients (move p X t).field,M t),x)
  have a₀:A 0=((Flow.coefficients p.field,M 0),x):=by simp [A,BeaconForce.move_zero]
  have ad:ContDiffAt ℝ 2 A 0:=((BeaconForce.coefficients p X).contDiffAt.prodMk ha).prodMk contDiffAt_const
  let E:=enter ∘ A
  have e₀:E 0=(Flow.coefficients (p.field.about (M 0)),b 0):=by
    simp only [E,comp_apply,a₀,enter,aboutCoeff,Flow.field_coefficients,h₀]
  have ed:ContDiffAt ℝ 2 E 0:=(enter_smooth.of_le (by simp)).contDiffAt.comp 0 ad
  have hG:=H.regular
  rw [←e₀] at hG
  let time (t:ℝ):=s+H.time (E t)
  have ht:time 0=s+T:=by simp only [time,e₀,H.time_eq]
  have htime:DifferentiableAt ℝ time 0:=by
    have h:=H.analytic_time
    rw [←e₀] at h
    exact (h.differentiableAt.comp 0 (ed.differentiableAt (by norm_num))).const_add s
  let P(w:Plane):=M w.1+H.flow (E w.1,w.2-s)
  have around (t:ℝ) (ht:t∈Icc s (s+T)):t-s∈Ioo (-H.δ) (T+H.δ):=by
    constructor <;> linarith only [ht.1,ht.2,H.pos]
  have hd (t:ℝ) (ht:t∈Icc s (s+T)):ContDiffAt ℝ 2 P (0,t):=by
    have h:ContDiffAt ℝ 2 (fun w:Plane=>(E w.1,w.2-s)) (0,t):=
      (ed.comp (f:=Prod.fst) ((0,t):Plane) contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
    exact (ha.comp (f:=Prod.fst) ((0,t):Plane) contDiffAt_fst).add (((hG.self_of_nhds.2 _ (around t ht)).1.contDiffAt).comp (f:=fun w:Plane=>(E w.1,w.2-s)) ((0,t):Plane) h)
  have ho (t:ℝ) (ht:t∈Icc s (s+T)):∀ᶠ w in 𝓝 ((0,t):Plane),
      HasDerivAt (fun r=>P (w.1,r)) ((move p X w.1).field.eval (P w)) w.2:=by
    have hp:ContinuousAt (fun w:Plane=>w.2-s) (0,t):=by fun_prop
    filter_upwards [continuousAt_fst.eventually (ed.continuousAt.eventually hG),
      hp.eventually (isOpen_Ioo.mem_nhds (around t ht))] with w hk hh
    have he:=(hk.2 (w.2-s) hh).2.scomp (h:=fun r:ℝ=>r-s) w.2 ((hasDerivAt_id' w.2).sub_const s)
    have hw:Flow.field (E w.1).1=((move p X w.1).field.about (M w.1)):=by
      simp only [E,comp_apply,enter,A,aboutCoeff,Flow.field_coefficients]
    rw [hw,FourCycles.Field.eval_about,one_smul] at he
    exact he.const_add (M w.1)
  have hstart:P (0,s)=u.L.z s:=by
    rw [hs]
    simp only [P,sub_self,hG.self_of_nhds.1];rfl
  have hsame:∀ t∈Icc s (s+T),P (0,t)=u.L.z t:=by
    have hh (t) (ht:t∈Icc s (s+T)):HasDerivAt (fun r=>P (0,r)) (p.field.eval (P (0,t))) t:=by
      simpa only [BeaconForce.move_zero] using (ho t ht).self_of_nhds
    exact FourCycles.Field.segment_unique hh (fun t _=>u.L.ode t) hstart
  have hf':∀ᶠ t in 𝓝 (0:ℝ),P (t,time t)-P (t,s)=(radius p M X x t,0):=by
    rw [←a₀] at hf
    filter_upwards [ad.continuousAt.eventually hf,ed.continuousAt.eventually hG] with t hf hg
    have hfin:H.flow (E t,H.time (E t))=(rayReturn (move p X t).field (M t) x,0):=hf.2
    simp only [P,time,add_sub_cancel_left,sub_self,hg.1,hfin]
    simp [E,enter,A,radius,Confinement.delta]
  have hend:u.L.z (s+T)=u.L.z s:=by
    have hg:=hf'.self_of_nhds
    rw [ht,hsame _ (right_mem_Icc.mpr (le_add_of_nonneg_right hT.le)),hstart,
      radius,BeaconForce.move_zero,Confinement.delta,he,sub_self] at hg
    exact sub_eq_zero.mp hg
  have hfirst:∀ t∈Ioo s (s+T),u.L.z t≠u.L.z s:=by
    intro t ht e
    have hh':t-s∈Ioo 0 T:=by constructor <;> linarith only [ht.1,ht.2]
    rw [←hsame _ (Ioo_subset_Icc_self ht),hs] at e
    simp only [P,e₀,H.agrees _ (Ioo_subset_Icc_self hh'),launch] at e
    exact hno _ hh' ((add_left_cancel e).symm ▸ (show (x,0)∈Rotation.ray from ⟨hh.pos,rfl⟩))
  exact ⟨T,⟨span_eq hT hend hfirst,⟨P,hsame,hd,ho⟩,time,ht,htime,hf'⟩⟩

theorem ending {z:ℝ→Plane} {S:Set ℝ} {b:ℝ} (g:Family p z X S) {e:ℝ→ℝ}
    (hs:e 0=b) (hd:DifferentiableAt ℝ e 0) (hb:b∈S):
    HasDerivAt (fun t=>g.f (t,e t)) (g.column b+deriv e 0 • p.field.eval (z b)) 0:=by
  have h:=((g.smooth b hb).differentiableAt (by norm_num)).hasFDerivAt
  have hv:=h.comp_hasDerivAt b ((hasDerivAt_const b (0:ℝ)).prodMk (hasDerivAt_id b))
  have he:fderiv ℝ g.f (0,b) (0,1)=p.field.eval (z b):=by
    have hh:=hv.unique (g.ode b hb).self_of_nhds
    simpa only [BeaconForce.move_zero,g.same b hb] using hh
  have hk:=h.comp_hasDerivAt_of_eq (0:ℝ) ((hasDerivAt_id (0:ℝ)).prodMk hd.hasDerivAt)
    (show ((0,b):Plane)=(0,e 0) by rw [hs])
  rw [show (1,deriv e 0)=((1,0):Plane)+deriv e 0 • ((0,1):Plane) by simp,map_add,map_smul,he] at hk
  exact hk

theorem Motion.derivative (h:Motion u M X s T x) {b:ℝ}
    (ht:HasDerivAt (radius p M X x) b 0) (hr:ReturnAt p.field Γ P r₀) (hn:deriv P r₀=1):
    orbit u X=weight u s*(b*(p.field.eval (u.L.z s)).2):=by
  have hl:s≤s+T:=by rw [h.duration];exact le_add_of_nonneg_right (sub_nonneg.mpr (u.d.ab.trans u.d.bc).le)
  have he:=ending h.g h.same h.regular (right_mem_Icc.mpr hl)
  have hi:=ending h.g (e:=fun _=>s) rfl (differentiableAt_const s) (left_mem_Icc.mpr hl)
  rw [deriv_const,zero_smul,add_zero] at hi
  have hk:=(he.fun_sub hi).unique ((ht.prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))).congr_of_eventuallyEq h.difference)
  have hh:u.L.z (s+T)=u.L.z s:=by rw [h.duration];exact u.d.periodic s
  rw [hh] at hk
  have ha:h.g.column (s+T)-h.g.column s=(b,0)-deriv h.time 0 • p.field.eval (u.L.z s):=by rw [←hk];abel
  rw [integral h.g h.duration hr hn,ha]
  simp only [ChamberTimeIntegral.det,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end Chambers.Sct.Jump.Wire.Fresh
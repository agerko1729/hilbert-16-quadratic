import StrandSector261

/-! The weighted variational integral of
    a neutral orbit may start at any phase. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open ChamberTimeIntegral (orbit clock clock_cont)
open ChamberEndpointVariation (inner outer)
namespace Period
variable {p:Params} {Γ:Orbit} {c:ChamberRight.Homoclinic p} {P:ℝ→ℝ} {r₀ s T:ℝ}
  {u:ChamberLoopGeometry.Data Γ c} {X:Column}
abbrev span (u:ChamberLoopGeometry.Data Γ c):=u.d.c-u.d.a
abbrev weight (u:ChamberLoopGeometry.Data Γ c):=ChamberTimeIntegral.trace p u.L.z u.d.a
theorem span_eq (hT:0<T) (hc:u.L.z (s+T)=u.L.z s) (hn:∀ t∈Ioo s (s+T),u.L.z t≠u.L.z s):
    T=span u:=by
  have hh:=u.L.period_of_hit hc
  rw [add_sub_cancel_left] at hh
  rcases lt_trichotomy T (span u) with h|h|h
  · have hlt:u.d.a+T<u.d.c:=by unfold span at h;linarith only [h]
    have he:=hh u.d.a
    rcases lt_trichotomy (u.d.a+T) u.d.b with hb|hb|hb
    · have hz:=u.d.rising _ ⟨lt_add_of_pos_right _ hT,hb⟩
      rw [he,u.d.turn_a] at hz;exact hz.false.elim
    · have hz:=u.d.straddle.1.trans u.d.straddle.2
      rw [←hb,he] at hz;exact hz.false.elim
    have hz:=u.d.falling _ ⟨hb,hlt⟩
    rw [he,u.d.turn_a] at hz;exact hz.false.elim
  · exact h
  have hz:0<span u:=sub_pos.mpr (u.d.ab.trans u.d.bc)
  exact (hn (s+span u) ⟨lt_add_of_pos_right _ hz,by linarith only [h]⟩ (u.d.periodic _)).elim

theorem cyclic (u:ChamberLoopGeometry.Data Γ c) (hr:ReturnAt p.field Γ P r₀) (hn:deriv P r₀=1):
    Periodic (weight u) (span u):=by
  let D(t:ℝ):=p.field.trace (u.L.z t)
  have hp:Periodic D (span u):=fun t=>congrArg p.field.trace (u.d.periodic t)
  have hd:Continuous D:=u.d.trace_cont
  intro t
  have hi: (∫ x in t..t+span u,D x)=0:=by
    rw [hp.intervalIntegral_add_eq t u.d.a,show u.d.a+span u=u.d.c by unfold span;ring]
    exact ChamberActualClock.period_trace u hr hn
  have hh:=intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (hd.intervalIntegrable t (t+span u)) (hd.intervalIntegrable (t+span u) u.d.a)
  rw [hi,zero_add] at hh
  exact congrArg Real.exp hh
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
    (fun t hu=>ChamberEndpointVariation.primitive u.L.ode (g.variation t (by rwa [uIcc_of_le ht] at hu)) u.d.a)
    ((clock_cont u.L.ode u.d.a X).intervalIntegrable s (s+T))
  have hh':=hw s
  unfold weight at hh'
  rw [orbit,hh,he]
  simp only [ChamberEndpointVariation.prim,hh',hc s,weight,ChamberTimeIntegral.det,Prod.fst_sub,Prod.snd_sub]
  ring
end Period
end Chambers.Sct.Jump.Wire
import WakeAdjoint261
import WakeMotion261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

namespace Gauge
open ChamberTimeIntegral (Column clock clock_cont)
open Wire.Period (ending radius)
variable {M:ℝ→Plane} {X:Column} {u:Loop p.field} {s t:ℝ}
theorem duration (h:Motion u M X s t x) (hi:∀r∈Ioo 0 u.T,u.z r≠u.z 0):t=u.T:=by
  rcases lt_trichotomy t u.T with he|he|he
  · have hh:=u.period_of_hit h.endAt
    rw [add_sub_cancel_left] at hh
    exact (hi t ⟨h.duration,he⟩ (by simpa using hh 0)).elim
  · exact he
  exact (h.first _ ⟨lt_add_of_pos_right _ u.pos,by linarith only [he]⟩ (u.per s)).elim
theorem cancel (h:Motion u M (baseY p) s t x) (he:Focus.Weak p) (hi:∀r∈Ioo 0 u.T,u.z r≠u.z 0)
    (hn:(∫ a in 0..u.T,p.field.trace (u.z a))=0)
    (ht:HasDerivAt (radius p M (baseY p) x) y 0) (hs:0<(p.field.eval (u.z s)).2):y=0:=by
  have hl:s≤s+t:=le_add_of_nonneg_right h.duration.le
  have hw:ChamberTimeIntegral.trace p u.z s (s+t)=1:=by
    unfold ChamberTimeIntegral.trace
    have hr:Periodic (fun r=>p.field.trace (u.z r)) u.T:=fun r=>congrArg p.field.trace (u.per r)
    rw [duration h hi,intervalIntegral.integral_symm,hr.intervalIntegral_add_eq s 0,zero_add,hn,neg_zero,Real.exp_zero]
  have hw₀:ChamberTimeIntegral.trace p u.z s s=1:=by simp [ChamberTimeIntegral.trace]
  have hb: (∫ r in s..s+t,clock p u.z s (baseY p) r)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>primitive he u.ode s r)
      ((clock_cont u.ode s (baseY p)).intervalIntegrable s (s+t)),hw,hw₀,h.endAt,sub_self]
  have hh:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hu=>ChamberEndpointVariation.primitive u.ode (h.g.variation r (by rwa [uIcc_of_le hl] at hu)) s)
    ((clock_cont u.ode s (baseY p)).intervalIntegrable s (s+t))
  rw [hb,ChamberEndpointVariation.prim,ChamberEndpointVariation.prim,hw,hw₀,h.endAt,one_mul,one_mul] at hh
  have he:=ending h.g h.same h.regular (right_mem_Icc.mpr hl)
  have hi:=ending h.g (e:=fun _=>s) rfl (differentiableAt_const s) (left_mem_Icc.mpr hl)
  rw [deriv_const,zero_smul,add_zero] at hi
  have hk:=(he.fun_sub hi).unique ((ht.prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))).congr_of_eventuallyEq h.difference)
  rw [h.endAt] at hk
  have ha:h.g.column (s+t)=(y,0)-deriv h.time 0 • p.field.eval (u.z s)+h.g.column s:=by rw [←hk];abel
  rw [ha] at hh
  apply (mul_eq_zero.mp _).resolve_right hs.ne'
  simp only [ChamberTimeIntegral.det,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh
  linarith only [hh]
theorem vanish (k:Peak v w) (h:Unit w v x) (hw:(decode v).α=0):Reed.lift w v x (baseY (decode v))=0:=by
  have hg:=h.2
  rw [dr_eq (k.at_hit h.1).differentiableAt,delta_eq h.1.ray k.eval,sub_eq_zero] at hg
  obtain ⟨G,hG,hr⟩:=h.1.ray.orbit k.eval h.1.fix
  obtain ⟨T,hT,z,hz,hper,he,hno,hd⟩:=hr.multiplier
  have hn:(∫ t in 0..T,(decode v).field.trace (z t))=0:=by
    rw [hg,←Real.exp_zero] at hd
    exact Real.exp_injective hd.symm
  let u:Loop (decode v).field:=⟨z,hz,⟨T/2,0,hno _ ⟨by linarith only [hT],by linarith only [hT]⟩⟩,T,hT,hper⟩
  have hb:launch (w v) x∈G∩markRay (w v):=hG.symm ▸ mem_singleton _
  obtain ⟨s,hs⟩:=he.symm.subset hb.1
  let X:=baseY (decode v)
  let m:=w ∘ walk v X
  have hh:m 0=w v:=by simp [m]
  have hc:ContDiffAt ℝ 2 (walk v X) 0:=by unfold walk;fun_prop
  have hd:ContDiffAt ℝ 2 m 0:=by
    have ha:AnalyticAt ℝ w (walk v X 0):=by simpa using k.smooth
    exact ha.contDiffAt.comp 0 hc
  obtain ⟨_,⟨b⟩⟩:=build (u:=u) (s:=s) (M:=m) (x:=x) (by rw [hh];exact hs) hd
    (by rw [hh];exact k.eval) (by rw [hh];exact h.1.ray) (by rw [hh];exact h.1.fix) X
  have hy:0<((decode v).field.eval (u.z s)).2:=by
    rw [show u.z s=launch (w v) x from hs];exact Variation.launch_positive k.eval k.height h.1.ray.pos
  have hu:HasDerivAt (radius (decode v) m X x) (Reed.lift w v x X) 0:=by
    have hi:=(hasDerivAt_const (0:ℝ) x).prodMk (walk_deriv v X)
    have hj:=(k.at_hit h.1).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hi (by simp)
    apply hj.congr_of_eventuallyEq
    filter_upwards [] with t
    change Confinement.delta (ChamberEndpointVariation.move (decode v) X t).field _ _=Confinement.delta (decode (walk v X t)).field _ _
    rw [walk_eq];rfl
  exact cancel b (focus k hw).2 hno hn hu hy
end Gauge
end Chambers.Sct.Jump.Shoal.Wake

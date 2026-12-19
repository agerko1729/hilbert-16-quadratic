import WakeCourse261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family)
open Wire.Period (radius)
namespace Gauge
variable {M:ℝ→Plane} {X:Column} {u:Loop p.field} {s T:ℝ}
structure Motion (u:Loop p.field) (M:ℝ→Plane) (X:Column) (s T x:ℝ) where
  duration:0<T
  endAt:u.z (s+T)=u.z s
  first:∀ t∈Ioo s (s+T),u.z t≠u.z s
  g:Family p u.z X (Icc s (s+T))
  time:ℝ→ℝ
  same:time 0=s+T
  regular:DifferentiableAt ℝ time 0
  difference:∀ᶠ t in 𝓝 (0:ℝ),g.f (t,time t)-g.f (t,s)=(radius p M X x t,0)

theorem build (hs:u.z s=launch (M 0) x) (ha:ContDiffAt ℝ 2 M 0)
    (hz:p.field.eval (M 0)=0) (hh:HasRay p.field (M 0) x) (he:rayReturn p.field (M 0) x=x) (X:Column) :
    ∃ T,Nonempty (Motion u M X s T x):=by
  obtain ⟨T,hT,b,H,h₀,h₁,hno,hf⟩:=hh.chart hz
  let A(t:ℝ):Flow.Data×ℝ:=((Flow.coefficients (ChamberEndpointVariation.move p X t).field,M t),x)
  have a₀:A 0=((Flow.coefficients p.field,M 0),x):=by simp [A,ChamberEndpointVariation.move_zero]
  have ad:ContDiffAt ℝ 2 A 0:=((ChamberEndpointVariation.coefficients p X).contDiffAt.prodMk ha).prodMk contDiffAt_const
  let E:=Confinement.enter ∘ A
  have e₀:E 0=(Flow.coefficients (p.field.about (M 0)),b 0):=by
    simp only [E,comp_apply,a₀,Confinement.enter,aboutCoeff,Flow.field_coefficients,h₀]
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
      HasDerivAt (fun r=>P (w.1,r)) ((ChamberEndpointVariation.move p X w.1).field.eval (P w)) w.2:=by
    have hp:ContinuousAt (fun w:Plane=>w.2-s) (0,t):=by fun_prop
    filter_upwards [continuousAt_fst.eventually (ed.continuousAt.eventually hG),
      hp.eventually (isOpen_Ioo.mem_nhds (around t ht))] with w hk hh
    have he:=(hk.2 (w.2-s) hh).2.scomp (h:=fun r:ℝ=>r-s) w.2 ((hasDerivAt_id' w.2).sub_const s)
    have hw:Flow.field (E w.1).1=((ChamberEndpointVariation.move p X w.1).field.about (M w.1)):=by
      simp only [E,comp_apply,Confinement.enter,A,aboutCoeff,Flow.field_coefficients]
    rw [hw,FourCycles.Field.eval_about,one_smul] at he
    exact he.const_add (M w.1)
  have hstart:P (0,s)=u.z s:=by
    rw [hs]
    simp only [P,sub_self,hG.self_of_nhds.1];rfl
  have hsame:∀ t∈Icc s (s+T),P (0,t)=u.z t:=by
    have hh (t) (ht:t∈Icc s (s+T)):HasDerivAt (fun r=>P (0,r)) (p.field.eval (P (0,t))) t:=by
      simpa only [ChamberEndpointVariation.move_zero] using (ho t ht).self_of_nhds
    exact FourCycles.Field.segment_unique hh (fun t _=>u.ode t) hstart
  have hf':∀ᶠ t in 𝓝 (0:ℝ),P (t,time t)-P (t,s)=(radius p M X x t,0):=by
    rw [←a₀] at hf
    filter_upwards [ad.continuousAt.eventually hf,ed.continuousAt.eventually hG] with t hf hg
    have hfin:H.flow (E t,H.time (E t))=(rayReturn (ChamberEndpointVariation.move p X t).field (M t) x,0):=hf.2
    simp only [P,time,add_sub_cancel_left,sub_self,hg.1,hfin]
    simp [E,Confinement.enter,A,radius,Confinement.delta]
  have hend:u.z (s+T)=u.z s:=by
    have hg:=hf'.self_of_nhds
    rw [ht,hsame _ (right_mem_Icc.mpr (le_add_of_nonneg_right hT.le)),hstart,
      radius,ChamberEndpointVariation.move_zero,Confinement.delta,he,sub_self] at hg
    exact sub_eq_zero.mp hg
  have hfirst:∀ t∈Ioo s (s+T),u.z t≠u.z s:=by
    intro t ht e
    have hh':t-s∈Ioo 0 T:=by constructor <;> linarith only [ht.1,ht.2]
    rw [←hsame _ (Ioo_subset_Icc_self ht),hs] at e
    simp only [P,e₀,H.agrees _ (Ioo_subset_Icc_self hh'),launch] at e
    exact hno _ hh' ((add_left_cancel e).symm ▸ (show (x,0)∈Rotation.ray from ⟨hh.pos,rfl⟩))
  exact ⟨T,⟨hT,hend,hfirst,⟨P,hsame,hd,ho⟩,time,ht,htime,hf'⟩⟩
end Gauge
end Chambers.Sct.Jump.Shoal.Wake

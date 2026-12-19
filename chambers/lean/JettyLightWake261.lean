import JettyLightFoot261

/-! The outgoing bottom moves strictly
    upward when its launch is displaced
    horizontally to the right. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Flex
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

variable {v:Site} {j b:ℝ} {Y:Site×ℝ→Plane}
namespace Hinge
variable (L:Hinge v Y 1 b)
private def fixedX:Column:=⟨0,0,0⟩
def run (t:ℝ):=L.g ((v,0),t)
def unpack (v:Site) (w:Plane):LaunchSite×ℝ:=((v,w.1),w.2)
def family : Family (decode v) L.run fixedX (Icc (-L.T) 0) where
  f:=L.g ∘ unpack v
  same _ _:=rfl
  smooth t ht:=by
    have hh:ContDiffAt ℝ 2 (unpack v) (0,t):=by unfold unpack;fun_prop
    exact (L.solve.self_of_nhds.2 t (L.extend ht)).1.contDiffAt.comp (f:=unpack v) (0,t) hh
  ode t ht:=by
    have hh:ContinuousAt (fun w:Plane=>(v,w.1)) (0,t):=by fun_prop
    filter_upwards [hh.eventually L.solve,continuousAt_snd.eventually_mem (isOpen_Ioo.mem_nhds (L.extend ht))] with w hz hw
    have he:move (decode v) fixedX w.1=decode v:=by simp [move,fixedX]
    have hd:=(hz.2 w.2 hw).2
    rw [he]
    rw [scaled,one_smul] at hd
    exact hd
theorem runs {t:ℝ} (ht:t∈Icc (-L.T) 0):HasDerivAt L.run ((decode v).field.eval (L.run t)) t:=by
  have hd:=(L.solve.self_of_nhds.2 _ (L.extend ht)).2
  rw [scaled,one_smul] at hd;exact hd
theorem start (h:HasDerivAt (fun t=>Y (v,t)) (1,0) 0):L.family.column (-L.T)=(1,0):=by
  have hr:=((L.family.smooth _ L.first).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (-L.T)))
  have hh:(fun t=>L.family.f (t,-L.T))=ᶠ[𝓝 0](fun t=>Y (v,t)):=
    ((show ContinuousAt (fun t:ℝ=>(v,t)) 0 by fun_prop).eventually L.solve).mono fun _ hz=>hz.1
  exact hr.unique (h.congr_of_eventuallyEq hh)
def wedge (t:ℝ):=ChamberTimeIntegral.det (L.family.column t) ((decode v).field.eval (L.run t))
theorem changeW {t:ℝ} (ht:t∈Icc (-L.T) 0):HasDerivAt L.wedge ((decode v).field.trace (L.run t)*L.wedge t) t:=by
  let p:=decode v
  let z:=L.run
  let η:=L.family.column
  have hf:=Retention.field_rate p.field (L.runs ht)
  have hv:=L.family.variation t ht
  unfold ChamberEndpointVariation.Vary at hv
  rw [show ChamberTimeIntegral.perturb (decode v) fixedX (L.run t)=0 by simp [ChamberTimeIntegral.perturb,fixedX],add_zero] at hv
  have hv₁ : HasDerivAt (fun t => (η t).1) (Retention.jac p.field (z t) (η t)).1 t := hv.fst
  have hv₂ : HasDerivAt (fun t => (η t).2) (Retention.jac p.field (z t) (η t)).2 t := hv.snd
  have hf₁ : HasDerivAt (fun s => (p.field.eval (z s)).1) (Retention.jac p.field (z t) (p.field.eval (z t))).1 t := hf.fst
  have hf₂ : HasDerivAt (fun s => (p.field.eval (z s)).2) (Retention.jac p.field (z t) (p.field.eval (z t))).2 t := hf.snd
  refine ((hv₁.mul hf₂).sub (hv₂.mul hf₁)).congr_deriv ?_
  dsimp only [wedge,ChamberTimeIntegral.det,Retention.jac,FourCycles.Field.trace,p,z,η]
  ring
theorem strict (h:HasDerivAt (fun t=>Y (v,t)) (1,0) 0):L.wedge 0<0:=by
  have he:L.wedge (-L.T)<0:=by
    have h₀:=L.down (-L.T) ⟨le_rfl,neg_neg_of_pos L.pos⟩
    rw [scaled,one_smul] at h₀
    simpa only [wedge,L.start h,ChamberTimeIntegral.det,one_mul,zero_mul,sub_zero,run] using h₀
  by_contra! hn
  have hc:ContinuousOn L.wedge (Icc (-L.T) 0):=fun t ht=>(L.changeW ht).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hz⟩:=intermediate_value_Icc (neg_nonpos.mpr L.pos.le) hc ⟨he.le,hn⟩
  have ht: -s≤L.T:=by linarith only [hs.1]
  have hf (t:ℝ) (ht:t∈Icc (-s) L.T): -t∈Icc (-L.T) 0:=by constructor <;> linarith only [ht.1,ht.2,hs.2]
  let K(t:ℝ):= -(decode v).field.trace (L.run (-t))
  let W(t:ℝ):=L.wedge (-t)
  have hK:ContinuousOn K (Icc (-s) L.T):=by
    have hp:Continuous (decode v).field.trace:=by unfold FourCycles.Field.trace FourCycles.Poly.dx FourCycles.Poly.dy;fun_prop
    exact fun t ht=>(hp.continuousAt.comp ((L.runs (hf t ht)).continuousAt.comp continuousAt_neg)).neg.continuousWithinAt
  have hD(t:ℝ) (ht:t∈Icc (-s) L.T):HasDerivAt W (K t*W t) t:=by
    have hg:=(L.changeW (hf t ht)).comp t (hasDerivAt_neg t)
    exact hg.congr_deriv (by unfold W K;ring)
  have he':=Strand.Thread.Chart.unique_linear ht hD (by simpa [W] using hz) hK
  exact he.ne he'

theorem positive (h:L.Foot) (hy:HasDerivAt (fun t=>Y (v,t)) (1,0) 0):0<deriv (fun t=>h.height (v,t)) 0:=by
  have hs:=L.strict hy
  have hh:(decode v).field.eval (L.run 0)=((decode v).R b,0):=by rw [run,L.stop,point,Params.field_nullcline _ L.turn.ne']
  simp only [wedge,hh,ChamberTimeIntegral.det,mul_zero,zero_sub,neg_neg_iff_pos] at hs
  have he:DifferentiableAt ℝ (fun t=>h.time (v,t)) 0:=
    h.smooth.differentiableAt.comp (f:=fun t:ℝ=>(v,t)) 0 (by fun_prop)
  have hd:HasDerivAt (fun t=>h.height (v,t)) (L.family.column 0).2 0:=
    L.family.endpoint (s:=fun t=>h.time (v,t)) L.last h.base he (by rw [hh])
  rw [hd.deriv];exact pos_of_mul_pos_left hs L.force.le
end Hinge
end Chambers.Sct.Jump.Wire.Flex
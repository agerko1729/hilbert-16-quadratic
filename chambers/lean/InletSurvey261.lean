import InletTrap261
import SctResidue261
/-! A positive first coefficient with an inward guard
    requires the strict low-index signed-sink inequalities. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
open Node.Elliptic (Trap)
theorem bounded_pair (h:Face f) (hn:Bridge.dual f≠0) (hs:shallow f) (hz:vel f 0=0)
    (ht:tr f 0<0):noPair f:=by
  have hp:=h.pushes
  rw [←Perturb.coefficients_field (Chart.process f),h.spec] at hp
  obtain ⟨hz',he⟩:=center hp hz
  have hh:=h.repels hn hs hz' h.height (he.trans_lt ht)
  have hk:Tests.Narrow (field f) 0:=by
    apply Tests.Narrow.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
    exact hh.subsingle h.height
  have hw:Tests.Clean (field f) 0:=by
    apply Tests.Clean.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
    exact hh.clean
  have hm (G:Set Plane) (hg:(field f).PeriodicOrbit G) (he:FourCycles.Surrounds G 0):G∈(field f).nest 0:=by
    obtain ⟨u⟩:=FourCycles.Retention.section_exists hg
    have hh:(field f).hyperbolic G:=⟨_,_,u.return_at hg,hw _ he _ _ (u.return_at hg)⟩
    refine ⟨(u.cycle_iff_isolated hg).mpr ?_,(field_eval _ _).trans hz,he⟩
    have hd:=u.disp_simple hh
    exact (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne hd
  exact fun _ h _ k=>hk (hm _ h.1 h.2) (hm _ k.1 k.2)

namespace Sheet
variable (a:Sheet)
def chart (t:ℝ):RChart:=⟨a.q,a.B+t,a.C,a.P-a.B,-1-a.Δ+a.B-2*a.C,2+a.q+a.Δ-a.B+a.C+t,1⟩
theorem translated (t:ℝ):Sct.frame (a.chart t) (-1,1)=a.F t:=by
  ext j;fin_cases j <;>simp [Sct.frame,chart,F,P] <;>ring
theorem root_chart (t:ℝ):(a.chart t).field.eval (-1,1)=0:=by
  ext <;>simp [chart,FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval,P];ring
theorem pr (t:ℝ):project (a.F t)=a.chart t:=by
  have hp:=frame_push (a.root_chart t)
  rw [a.translated] at hp
  have hk:Chart.shear (a.F t)=Id2:=by simp [Chart.shear,F,Id2]
  have hm:Chart.offset (a.F t)=(-1,1):=by simp [Chart.offset,F]
  unfold project Chart.process
  rw [hk,hm,(change_spec Id2 _ _ id_pos.ne').unique hp]
  rfl
theorem dual (t:ℝ):Bridge.dual (a.F t)=
    (1+a.q)*a.P*(a.B+t)*(a.C*(1-2*a.q)^2-a.q*(a.B+t)^2):=by
  simp [Bridge.dual,Bridge.larger,Node.Elliptic.key,F,P]
namespace Valid
variable {a} (h:a.Valid)
include h
theorem probe:∀ᶠ t in 𝓝[<] (0:ℝ),Bridge.dual (a.F t)≠0:=by
  have hz (b:ℝ):∀ᶠ t in 𝓝[<] (0:ℝ),b+t≠0:=by
    by_cases he:b=0
    · rw [he];exact eventually_mem_nhdsWithin.mono fun t ht=>by simpa using (show t<0 from ht).ne
    exact ((continuousAt_const.add continuousAt_id).eventually_ne (by simpa using he)).filter_mono nhdsWithin_le_nhds
  have ho:∀ᶠ t in 𝓝[<] (0:ℝ),a.C*(1-2*a.q)^2-a.q*(a.B+t)^2≠0:=by
    have hc:Continuous (fun t:ℝ=>a.C*(1-2*a.q)^2-a.q*(a.B+t)^2):=by fun_prop
    by_cases he:a.C*(1-2*a.q)^2-a.q*a.B^2=0
    · filter_upwards [self_mem_nhdsWithin,hz (2*a.B)] with t ht hh hn
      apply mul_ne_zero (mul_ne_zero h.1.1.ne' (show t<0 from ht).ne) hh
      linear_combination he - hn
    exact (hc.continuousAt.eventually_ne (by simpa using he)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ho,hz a.B] with t ht hb
  rw [a.dual];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (add_pos one_pos h.1.1).ne' h.leading.ne') hb) ht
theorem water (hs:0<a.sign) (hp:Trap (a.F 0)):∀ᶠ t in 𝓝[<] (0:ℝ),¬shallow (a.F t):=by
  filter_upwards [self_mem_nhdsWithin,h.probe,h.twins hs hp] with t ht hn he ho
  exact he (bounded_pair (h.range _) hn ho (a.mark t).1 ((a.mark t).2.1.trans_lt ht))
theorem depth (hs:0<a.sign) (hp:Trap (a.F 0)):
    ¬OpenShallow (a.F 0) ∧ 0<a.B ∧ a.q<1/3:=by
  have hh:=h.water hs hp
  constructor
  · intro hg
    have hc:Tendsto a.F (𝓝[<] (0:ℝ)) (𝓝 (a.F 0)):=(a.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t,ht,hu⟩:=(hh.and (hc.eventually hg)).exists
    exact ht (hu (h.range _))
  obtain ⟨t,ht,hu⟩:=(eventually_mem_nhdsWithin.and hh).exists
  unfold shallow at hu
  rw [a.pr] at hu
  push Not at hu
  obtain ⟨hb,w,hd⟩:=hu
  change 0<a.B+t at hb
  exact ⟨by linarith only [show t<0 from ht,hb],hd.1.2.1.2.1⟩
end Valid
end Sheet

end Chambers.Sct.Inlet

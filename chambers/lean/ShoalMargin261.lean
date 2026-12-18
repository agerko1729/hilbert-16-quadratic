import ShoalSlope261
/-! Positive variation with respect to the trace
    margin at a zero-radius displacement. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)

open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Patch
open RootsChart (coeff cut Smooth cut_smooth)
def shift (v:Site) (t:ℝ):Book:=((base v,0),t)
def heightY (a:Site→Plane) (v:Site) (t:ℝ):=(a (form (shift v t))).2
variable (k:Peak v a) (hq:Quint v) (H:Signed (decode v).field (a v))
include k hq

theorem y_base:heightY a v 0=(decode v).A:=by
  change (a (form (zero v))).2=_
  rw [at_base k hq,(focus k hq.1).1];rfl
theorem y_reg:DifferentiableAt ℝ (heightY a v) 0:=by
  have hd:DifferentiableAt ℝ (shift v) 0:=by unfold shift;fun_prop
  exact ((args_reg k hq).differentiableAt.comp 0 hd).fst.snd.snd
theorem y_test:∀ᶠ t in 𝓝 (0:ℝ),(decode v).R (heightY a v t)= -t ∧
    tr (F (form (shift v t))) (a (form (shift v t)))=(decode v).h (heightY a v t):=by
  have ht:ContinuousAt (shift v) 0:=by unfold shift;fun_prop
  have hh:=((tends k hq).comp ht.tendsto)
  filter_upwards [ht.eventually (at_mark k hq),hh.eventually (range_near k.well.mode),
    hh.eventually (k.smooth.continuousAt.snd.eventually_const_lt k.height)] with t he hp hy
  let w:=form (shift v t)
  have hw:(decode w).R (heightY a v t)=0:=(null hp he).2
  have h₁:=congrArg (fun v:Site=>v.2.2.2) (at_base k hq)
  change cap (axis v) v.2.2.1+0=v.2.2.2 at h₁
  have h₂:(decode w).R (heightY a v t)=(decode v).R (heightY a v t)+t:=by
    unfold Params.R Params.xNull decode w form paint shift base
    dsimp only
    rw [add_zero] at h₁
    rw [h₁];unfold axis;dsimp only;ring
  have hn: (decode w).field.trace (a w)=(decode w).h (a w).2:=
    Params.mark_trace ((decode w).saddleRange_of_cases (.inl hp)) hy ((Ascend.evalu ..).trans he)
  exact ⟨by linarith only [hw,h₂],(Ascend.trace ..).symm.trans hn⟩
theorem y_positive:0<deriv (heightY a v) 0:=by
  have ha:=k.well.mode.1
  have hs:=slope_neg _ k.well.bound ha (.inl le_rfl)
  have hh:HasDerivAt (decode v).R (Confinement.slope (decode v) (decode v).A) (heightY a v 0):=by
    rw [y_base k hq];exact slope_deriv _ ha.ne'
  have hd:=hh.comp 0 (y_reg k hq).hasDerivAt
  have he:(decode v).R ∘ heightY a v =ᶠ[𝓝 0] (fun t=>-t):=(y_test k hq).mono fun _ h=>h.1
  have ht:=hd.unique ((hasDerivAt_id' (0:ℝ)).fun_neg.congr_of_eventuallyEq he)
  exact pos_of_mul_neg_right (ht.trans_lt (by norm_num)) hs.le
theorem margin:0<J H (zero v):=by
  let T := fun t => Signed.timeOf H (args a (shift v t))
  have hT : 0<T 0 := by
    change 0<Signed.timeOf H (args a (zero v))
    rw [at_args k hq,Signed.time_base]
    exact (hasTrace k hq).Tpos
  have hd : DifferentiableAt ℝ (shift v) 0 := by unfold shift;fun_prop
  have htd : DifferentiableAt ℝ T 0 := by
    have hh := (Signed.time_analytic H).differentiableAt
    rw [←at_args k hq] at hh
    exact (hh.comp _ (args_reg k hq).differentiableAt).comp 0 hd
  have hf : (fun t => gap H (shift v t)) =ᶠ[𝓝 0]
      (fun t => Real.exp ((heightY a v t-(decode v).A)*((1+heightY a v t)/heightY a v t/2*T t))-1) := by
    filter_upwards [y_test k hq,hd.continuousAt.eventually (at_mark k hq),
      ((((works k.q).prodMk k.smooth.continuousAt).tendsto.comp (tends k hq)).comp hd.continuousAt.tendsto).eventually (Chambers.Hopf.gap_zero (f:=F v) H (hasTrace k hq))]
      with t hh hz hg
    change Signed.gap H (Chambers.Hopf.rad ((F (form (shift v t)),a (form (shift v t)))))=_
    simp only [Function.comp_apply] at hg
    refine (hg hz).2.trans ?_
    rw [hh.2,Params.h]
    change Real.exp ((_ - _)*(1+_)/_/2*T t)-1=_
    ring_nf
  let g := fun t => (1+heightY a v t)/heightY a v t/2*T t
  have hg : 0<g 0 := by
    unfold g
    rw [y_base k hq]
    have := k.well.mode.1
    positivity
  have hg' : DifferentiableAt ℝ g 0 := by
    have hy := y_reg k hq
    have h₀ : heightY a v 0≠0 := by rw [y_base k hq];exact k.well.mode.1.ne'
    unfold g;fun_prop
  have hh := (((((y_reg k hq).hasDerivAt.sub_const (decode v).A).fun_mul hg'.hasDerivAt).exp).sub_const 1)
  have hm := (hh.congr_of_eventuallyEq hf).deriv
  simp only [y_base k hq,sub_self,zero_mul,add_zero,Real.exp_zero,one_mul] at hm
  change 0<dslope (fun t => gap H (shift v t)) 0 0
  rw [dslope_same,hm]
  exact mul_pos (y_positive k hq) hg

end Patch

end Chambers.Sct.Jump.Shoal

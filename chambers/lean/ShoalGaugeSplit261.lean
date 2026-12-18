import ShoalSceneSplit261

/-! Uniform lower and upper estimates for
    the two bottom response functions. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
namespace Spectacle
variable {p:Board v c} {b:Spectacle v p} {w:Site} {x:Plane} {L M R:ℝ}
namespace Signal
variable (s:b.Signal)
structure Gauge (L M:ℝ) (w:Site) (t:ℝ):Prop where
  yreg:ContinuousAt s.y (w,t)
  zreg:ContinuousAt s.z (w,t)
  gain:0<t → s.y (w,0)+2*L*t<s.y (w,t)
  limit:0<t → s.z (w,t)<s.z (w,0)+M*t
  send:Nonempty (Dip (F w) (b.Y (w,t)) (point w (s.y (w,t))))
  pull:Nonempty (Dip (-F w) (b.Z (w,t)) (point w (s.z (w,t))))
theorem estimates:∃ L M,0<L ∧ 0<M ∧ ∀ᶠ w in 𝓝 ((v,0):LaunchSite),s.Gauge L M w.1 w.2:=by
  let L:=deriv (fun t=>s.y (v,t)) 0/3
  let M:=max (deriv (fun t=>s.z (v,t)) 0) 0+1
  have hL:0<L:=div_pos s.pos (by norm_num)
  have hM:0<M:=by unfold M;exact add_pos_of_nonneg_of_pos (le_max_right ..) one_pos
  have hj:DifferentiableAt ℝ (fun t:ℝ=>(v,t)) 0:=by fun_prop
  have hy:HasDerivAt (fun t:ℝ=>s.y (v,t)) (deriv (fun t=>s.y (v,t)) 0) 0:=
    (s.Yreg.differentiableAt.comp (f:=fun t:ℝ=>(v,t)) 0 hj).hasDerivAt
  have hz:HasDerivAt (fun t:ℝ=>s.z (v,t)) (deriv (fun t=>s.z (v,t)) 0) 0:=
    (s.Zreg.differentiableAt.comp (f:=fun t:ℝ=>(v,t)) 0 hj).hasDerivAt
  let A(w:LaunchSite):=s.y w-2*L*w.2
  let B(w:LaunchSite):=M*w.2-s.z w
  have ha:AnalyticAt ℝ A (v,0):=s.Yreg.sub (analyticAt_const.mul analyticAt_snd)
  have hb:AnalyticAt ℝ B (v,0):=(analyticAt_const.mul analyticAt_snd).sub s.Zreg
  have hd:0<deriv (fun t=>A (v,t)) 0:=by
    have he:=hy.fun_sub ((hasDerivAt_id' (0:ℝ)).const_mul (2*L))
    change 0<deriv (fun t=>s.y (v,t)-2*L*t) 0
    rw [he.deriv];unfold L;linarith only [s.pos]
  have he:0<deriv (fun t=>B (v,t)) 0:=by
    have he:=((hasDerivAt_id' (0:ℝ)).const_mul M).fun_sub hz
    change 0<deriv (fun t=>M*t-s.z (v,t)) 0
    rw [he.deriv];unfold M;linarith only [le_max_left (deriv (fun t=>s.z (v,t)) 0) 0]
  refine ⟨L,M,hL,hM,?_⟩
  filter_upwards [gains ha hd,gains hb he,s.fits,s.Yreg.eventually_analyticAt,s.Zreg.eventually_analyticAt]
    with w h₁ h₂ hh hy hz
  refine ⟨hy.continuousAt,hz.continuousAt,?_,?_,hh.1,hh.2⟩
  · intro ht;have hp:=h₁ ht
    unfold A at hp
    change s.y (w.1,0)+2*L*w.2<s.y w
    linarith only [hp]
  intro ht;have hp:=h₂ ht
  unfold B at hp
  change s.z w<s.z (w.1,0)+M*w.2
  linarith only [hp]

structure Uniform (L M R:ℝ) (w:Site):Prop where
  band:b.Band w
  level:s.z (w,0)-s.y (w,0)=p.gap w
  all:∀ t∈Ico 0 R,s.Gauge L M w t
theorem bounds:∃ L M R,0<L ∧ 0<M ∧ 0<R ∧ ∀ᶠ w in 𝓝 v,s.Uniform L M R w:=by
  obtain ⟨L,M,hL,hM,ht⟩:=s.estimates
  obtain ⟨P,hP,T,hT,h⟩:=mem_nhds_prod_iff.mp ht
  obtain ⟨l,r,hr,he⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  refine ⟨L,M,r,hL,hM,hr.2,?_⟩
  filter_upwards [hP,s.level,b.near] with w hw hl hb
  exact ⟨hb,hl,fun t ht=>h (show (w,t)∈P ×ˢ T from ⟨hw,he ⟨hr.1.trans_le ht.1,ht.2⟩⟩)⟩
end Signal
end Spectacle

end Chambers.Sct.Jump.Shoal

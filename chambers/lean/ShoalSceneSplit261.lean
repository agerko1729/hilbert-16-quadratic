import ShoalPanel261

/-! Lift both finite shooting families to
    the physical parameter space. -/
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
namespace Board
variable (p:Board v c)
def spot (w:Site):Strand.Site:=(F w,p.S.a w)
theorem analytic_spot:AnalyticAt ℝ p.spot v:=
  (model_analytic p.S.info.well.mode.2.2.1).prod p.S.info.smooth
def bottom (_p:Board v c):ℝ:=(decode v).A-c.M
theorem lpoint:p.l.height v=p.bottom:=p.l.value
theorem rpoint:p.r.height v=p.bottom:=p.r.value
theorem expanding:Nonempty (Fan (p.spot v)):=by
  have hm:=p.S.info.solve.self_of_nhds
  have hw:=p.S.info.well
  have hy:=hm.pos hw
  refine Strand.fan ?_ hm.neg ?_
  · simpa [Strand.mat,spot,Affine.jac,F,Bautin.model] using hy
  obtain ⟨m,_,_,_,hd,_,_,ht,_⟩:=Confinement.limiting_mark _ hw.bound
  have hn:p.S.a v≠m:=by
    intro he
    have h:=hm.neg
    rw [he] at h
    exact (hd.trans_eq (Ascend.determinant ..)).not_gt h
  exact (ht _ hy.le hn ((Ascend.evalu ..).trans hm.eval)).trans_eq (Ascend.trace ..)
end Board

structure Spectacle (v:Site) {c:Knot v} (p:Board v c) where
  B:Fan (p.spot v)
  κ:ℝ
  N:ℝ
  l:ℝ
  high:(decode v).A<l
  near:∀ᶠ w in 𝓝 v,B.Band κ N (p.spot w) l
theorem Board.scene (p:Board v c):Nonempty (Spectacle v p):=by
  obtain ⟨B⟩:=p.expanding
  have ht:(decode v).A<(p.spot v).2.2:=p.S.info.solve.self_of_nhds.above p.S.info.well
  obtain ⟨κ,N,l,hh,_,he⟩:=B.dress ht
  exact ⟨⟨B,κ,N,l,hh,((p.analytic_spot.continuousAt.eventually he).and p.S.info.solve).mono fun _ h=>h.1 h.2.eval⟩⟩
namespace Spectacle
variable {p:Board v c} (b:Spectacle v p)
abbrev Band(w:Site):=b.B.Band b.κ b.N (p.spot w) b.l
def K (_b:Spectacle v p) (w:LaunchSite):Strand.Trace:=(p.spot w.1,w.2)
def Y (z:LaunchSite):=b.B.base b.l (b.K z)
def Z (z:LaunchSite):=b.B.apex b.l (b.K z)
theorem stream:AnalyticAt ℝ b.K (v,0):=
  (p.analytic_spot.comp (f:=Prod.fst) (x:=((v,0):LaunchSite)) analyticAt_fst).prod analyticAt_snd
theorem yreg:AnalyticAt ℝ b.Y (v,0):=b.near.self_of_nhds.smooth_base.comp (f:=b.K) (x:=(v,0)) b.stream
theorem zreg:AnalyticAt ℝ b.Z (v,0):=b.near.self_of_nhds.smooth_apex.comp (f:=b.K) (x:=(v,0)) b.stream
theorem yrates:HasDerivAt (fun t:ℝ=>b.Y (v,t)) (1,0) 0:=
  ((hasDerivAt_id' (0:ℝ)).const_add (b.B.left (p.spot v,b.l))).prodMk (hasDerivAt_const (0:ℝ) b.l)
theorem anchors:∀ᶠ w in 𝓝 v,
    Nonempty (Dip ((1:ℝ) • F w) (b.Y (w,0)) (point w (p.r.height w))) ∧
    Nonempty (Dip ((-1:ℝ) • F w) (b.Z (w,0)) (point w (p.l.height w))):=by
  have hl:p.bottom<b.l:=(sub_lt_self _ c.bottom).trans b.high
  filter_upwards [p.rails,b.near,p.r.analytic.continuousAt.eventually_lt_const (p.rpoint.trans_lt hl),
    p.l.analytic.continuousAt.eventually_lt_const (p.lpoint.trans_lt hl)] with w hk hw hr hl
  obtain ⟨_,⟨l⟩,⟨r⟩⟩:=hk
  obtain ⟨s,hs,he⟩:=r.base hw hr
  obtain ⟨t,ht,hf⟩:=l.apex hw hl
  constructor
  · have hh:=r.dip hs;rw [he] at hh;exact hh
  have hh:=l.dip ht;rw [hf] at hh;exact hh
structure Signal where
  y:LaunchSite→ℝ
  z:LaunchSite→ℝ
  Yreg:AnalyticAt ℝ y (v,0)
  Zreg:AnalyticAt ℝ z (v,0)
  pos:0<deriv (fun t=>y (v,t)) 0
  fits:∀ᶠ w in 𝓝 (v,0),Nonempty (Dip (F w.1) (b.Y w) (point w.1 (y w))) ∧
    Nonempty (Dip (-F w.1) (b.Z w) (point w.1 (z w)))
  level:∀ᶠ w in 𝓝 v,z (w,0)-y (w,0)=p.gap w

theorem signal:Nonempty b.Signal:=by
  obtain ⟨⟨l⟩,⟨r⟩⟩:=b.anchors.self_of_nhds
  rw [p.rpoint] at l
  rw [p.lpoint] at r
  have hq:=p.S.info.well.mode.2.2.1
  have hp:0<p.bottom:=sub_pos.mpr c.positive
  have hr:0<(decode v).R p.bottom:=ChamberLoopGeometry.bottom c
  obtain ⟨i⟩:=hinge hq hp hr (by norm_num) b.yreg l
  obtain ⟨j⟩:=hinge hq hp hr (by norm_num) b.zreg r
  obtain ⟨s⟩:=i.foot
  obtain ⟨t⟩:=j.foot
  refine ⟨⟨s.height,t.height,s.analytic,t.analytic,i.positive s b.yrates,?_,?_⟩⟩
  · simpa only [one_smul,neg_one_smul] using s.dips.and t.dips
  have hc:ContinuousAt (fun w:Site=>(w,(0:ℝ))) v:=by fun_prop
  filter_upwards [b.anchors,hc.eventually s.dips,hc.eventually t.dips] with w h₀ h₁ h₂
  have hl:s.height (w,0)=p.r.height w:=by have hh:=congrArg Prod.snd (h₁.some.unique h₀.1.some);exact hh
  have hr:t.height (w,0)=p.l.height w:=by have hh:=congrArg Prod.snd (h₂.some.unique h₀.2.some);exact hh
  rw [hl,hr];rfl
end Spectacle

end Chambers.Sct.Jump.Shoal

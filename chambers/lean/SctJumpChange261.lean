import SctJumpGuide261
import AscendTilt261

/-! A comparison valid on a uniform interval
    of travel for approaching singleton fields. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open Ascend.Motion
variable {a : Site→Plane} {v : Site} {x y : ℝ}

theorem gains {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E×ℝ→ℝ} {z : E}
    (h : AnalyticAt ℝ G (z,0)) (hd : 0<deriv (fun t=>G (z,t)) 0) :
    ∀ᶠ u in 𝓝 (z,(0:ℝ)),0<u.2 → G (u.1,0)<G u:=by
  obtain ⟨T,hT,hs⟩:=Ascend.Motion.duration (spread h hd)
  filter_upwards [continuousAt_fst.eventually hs,continuousAt_snd.eventually_mem (Iio_mem_nhds hT)]
    with w hs ht ht'
  have ha : StrictMonoOn (fun t=>G (w.1,t)) (Icc 0 T):=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t hh=>(differentiableAt_of_deriv_ne_zero (hs t hh).ne').continuousAt.continuousWithinAt)
      (fun t hh=>hs t (interior_subset hh))
  exact ha ⟨le_rfl,hT.le⟩ ⟨ht'.le,ht.le⟩ ht'

namespace Guide
variable (g : Guide a v x)
theorem origin : g.path ((x,v),0)=(x,v):=g.starts.self_of_nhds
def aim (s : Node×ℝ) := (g.path s).2
@[simp] theorem aim_zero : g.aim ((x,v),0)=v:=congrArg Prod.snd g.origin
theorem analytic : AnalyticAt ℝ g.aim ((x,v),0):=analyticAt_snd.comp g.smooth
theorem lifting (y : ℝ) : HasDerivAt (fun t=>(y,g.aim ((x,v),t))) g.velocity 0:=by
  have he : ((0:ℝ),g.velocity.2)=g.velocity:=by rw [←g.space]
  exact ((hasDerivAt_const 0 y).prodMk g.move.snd).congr_deriv he
def sample (H : Node→ℝ) (s : (ℝ×Node)×ℝ):=H (s.1.1,g.aim (s.1.2,s.2))
theorem sample_at {H : Node→ℝ} (h : AnalyticAt ℝ H (y,v)) :
    AnalyticAt ℝ (g.sample H) ((y,(x,v)),0):=by
  have hs : AnalyticAt ℝ (fun u : (ℝ×Node)×ℝ=>(u.1.2,u.2)) ((y,(x,v)),0):=
    (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
  have ht : AnalyticAt ℝ (fun u : (ℝ×Node)×ℝ=>(u.1.1,g.aim (u.1.2,u.2))) ((y,(x,v)),0):=
    (analyticAt_fst.comp analyticAt_fst).prod (g.analytic.comp (x:=((y,(x,v)),0)) (f:=fun u : (ℝ×Node)×ℝ=>(u.1.2,u.2)) hs)
  have hh : AnalyticAt ℝ H (y,g.aim ((x,v),0)):=by rw [g.aim_zero];exact h
  exact hh.comp (x:=((y,(x,v)),0)) (f:=fun u : (ℝ×Node)×ℝ=>(u.1.1,g.aim (u.1.2,u.2))) ht
theorem improves {H : Node→ℝ} (h : AnalyticAt ℝ H (y,v))
    (hd : 0<deriv (fun t=>H (y,g.aim ((x,v),t))) 0) :
    ∀ᶠ w : ℝ×(Node×ℝ) in 𝓝 (y,((x,v),0)),0<w.2.2 → H (w.1,w.2.1.2)<H (w.1,g.aim w.2):=by
  have hc : ContinuousAt (fun u : ℝ×(Node×ℝ)=>((u.1,u.2.1),u.2.2)) (y,((x,v),0)):=by fun_prop
  filter_upwards [hc.eventually (gains (g.sample_at h) hd),continuousAt_snd.fst.eventually g.starts] with w h ht hp
  specialize h hp
  simpa only [sample,aim,ht,Prod.mk.eta] using h
theorem up (k : Pivot a v x) (hu : Unit a v y) (hy : x<y) :
    ∀ᶠ w : ℝ×(Node×ℝ) in 𝓝 (y,((x,v),0)),0<w.2.2 → D a (w.1,w.2.1.2)<D a (w.1,g.aim w.2):=by
  have h:=k.frame.at_hit hu.1
  apply g.improves h
  have hd:=h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (g.lifting y) (by simp)
  rw [show deriv (fun t=>D a (y,g.aim ((x,v),t))) 0=_ from hd.deriv]
  exact g.right y hu hy
theorem down (k : Pivot a v x) (hu : Unit a v y) (hy : y<x) :
    ∀ᶠ w : ℝ×(Node×ℝ) in 𝓝 (y,((x,v),0)),0<w.2.2 → D a (w.1,g.aim w.2)<D a (w.1,w.2.1.2):=by
  have h:=k.frame.at_hit hu.1
  have hd:=h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (g.lifting y) (by simp)
  have hp : 0<deriv (fun t=>-D a (y,g.aim ((x,v),t))) 0:=by
    rw [show deriv (fun t=>-D a (y,g.aim ((x,v),t))) 0=_ from hd.neg.deriv]
    exact neg_pos.mpr (g.left y hu hy)
  exact (g.improves h.neg hp).mono (fun _ h ht=>neg_lt_neg_iff.mp (h ht))
theorem rise (k : Pivot a v x) (hu : Unit a v x) :
    ∀ᶠ w : ℝ×(Node×ℝ) in 𝓝 (x,((x,v),0)),0<w.2.2 → dr a (w.1,w.2.1.2)<dr a (w.1,g.aim w.2):=by
  have h:=k.frame.at_hit hu.1
  apply g.improves (k.frame.at_slope hu.1)
  have hd:=col_D (a:=rad) h (g.lifting x) (by simp)
  rw [show deriv (fun t=>dr a (x,g.aim ((x,v),t))) 0=_ from hd.deriv]
  exact g.slope hu
end Guide
end Chambers.Sct.Jump

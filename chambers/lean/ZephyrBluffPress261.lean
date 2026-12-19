import ZephyrBrookEnd261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Bluff
open Stream.Rill Brook
open Arch.Arc.Loom (Scene)
variable {t R:ℝ} {a:Scene p (vertex p)}
open Motion (col)
theorem sweep (a:Scene p (vertex p)) (h:High p) (k:Dock p (vertex p) R) (ht:Touch 1 true f (codeP p))
    (hx:0<x):∀ᶠw:Shelf.Site×ℝ in 𝓝 (codeP p,p.A),∀y∈Icc x R,
     Cross (param w.1) (a.mark w.1) y→DifferentiableAt ℝ a.gap (w.1,y) ∧
      0<fderiv ℝ a.gap (w.1,y) (deriv (road p) w.2,0):=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  have hr:=k.stem y ⟨hx.trans_le hy.1,hy.2⟩
  have hg:AnalyticAt ℝ a.gap (codeP p,y):=(a.reg h.toSun hr k.zero).1
  let g:=fun u:(Shelf.Site×ℝ)×ℝ=>(u.1.1,u.2)
  have hF:ContinuousAt g ((codeP p,p.A),y):=continuousAt_fst.fst.prodMk continuousAt_snd
  by_cases H:Δ p (vertex p) y=0
  swap
  · have hh:=hg.continuousAt.eventually_ne (by simpa using H : a.gap (codeP p,y)≠0)
    filter_upwards [hF.eventually hh] with u hu he
    exact (hu (sub_eq_zero.mpr he.fix)).elim
  have hh:Cross p (vertex p) y:=⟨k.zero,h.pos,hr,sub_eq_zero.mp H⟩
  have hj:=response_pos a h hh (Brook.neutral ⟨k.toGood,h.angle,h.pole⟩ h.bright ht hh)
  have hb:0<fderiv ℝ a.gap (codeP p,y) (deriv (road p) p.A,0):=by
    rw [(h.roadD le_rfl).deriv,run,h.first k.toGood,Shelf.recover,
      show ((k₀ p p.A • crosswind p (dir p)),(0:ℝ))=k₀ p p.A • (crosswind p (dir p),0) by simp,map_smul]
    exact mul_pos (h.positive le_rfl) hj
  have hC:ContinuousAt (deriv (road p)) p.A:=by
    have hp:=h.pos
    have hu:=h.posR le_rfl
    have hv:ContDiffAt ℝ 1 (fun t=>Real.sqrt (Brook.ratio p t)) p.A:=
      ContDiffAt.sqrt (by unfold Brook.ratio Brook.X;fun_prop (disch:=positivity)) hu.ne'
    have ha:ContDiffAt ℝ 1 (road p) p.A:=by
      unfold road Arch.chart Brook.b Brook.scale Brook.X
      fun_prop
    exact (ha.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hD:ContinuousAt (fun u:(Shelf.Site×ℝ)×ℝ=>fderiv ℝ a.gap (g u) (deriv (road p) u.1.2,0)) ((codeP p,p.A),y):=
    (hg.fderiv.continuousAt.comp_of_eq hF rfl).clm_apply
       ((hC.comp_of_eq continuousAt_fst.snd rfl).prodMk continuousAt_const)
  filter_upwards [hF.eventually hg.eventually_analyticAt,hD.eventually_mem (Ioi_mem_nhds hb)] with w hw hd _
  exact ⟨hw.differentiableAt,hd⟩
end Bluff

end Zephyr
end Chambers.Ascend.Dune

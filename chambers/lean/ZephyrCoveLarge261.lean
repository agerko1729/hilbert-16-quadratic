import ZephyrBluffEnd261
import AscendDuneReelProbe261
import AscendDuneKnitLanding261
import AscendDuneReelDetect261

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

namespace Cove
open Arch.Knit (Key Row Vars key stem tilt put put_stem raise frame W M yard Up Window PeakLevel rail rising solve Graph raise_deriv)
open Arch.Reel (Design Pole)
open FourCycles.Confinement (Signed)
local notation "DN" => Arch.Knit.D
local notation "base" => Arch.Reel.Design.base
local notation "origin" => Arch.Knit.origin
variable {t L R:ℝ} {Y:Row→ℝ}
open Arch.Arc.Loom (Scene)
theorem single (h:Rest p) (ht:0<p.θ) (hv:Ascend.score p=0) (hx:Cross p (vertex p) x) (hy:Cross p (vertex p) y):x=y:=by
  have hh {x y:ℝ} (hx:Cross p (vertex p) x) (hy:Cross p (vertex p) y):¬x<y:=by
    intro he
    have hp:=disk_return hy.periodic hy.surrounds hy.zero (horiz p) hy.ray.pos hy.launch_mem
    have hg (s) (hs : s∈Icc x y) := hp _ ⟨hx.ray.pos.trans_le hs.1,hs.2⟩
    obtain ⟨t,ht',hu,hs⟩ := find_cross false (f:=Δ p _) he
      (fun t he=>((hg t he).regular h.zero).1.sub analyticAt_id)
      ⟨(sub_eq_zero.mpr hx.fix).ge,(sub_eq_zero.mpr hy.fix).le⟩
    exact (Stream.Rill.eq_hot h ht hv ⟨h.zero,h.pos,hg _ ht',sub_eq_zero.mp hu⟩).not_ge hs
  exact le_antisymm (le_of_not_gt (hh hy hx)) (le_of_not_gt (hh hx hy))
def Safe (a:Design p) (w:Shelf.Site) (L:ℝ):= ∃R,Dock (param w) (a.mark w) R ∧
   ∀x,L≤x→Cross (param w) (a.mark w) x→0<deriv (Δ (param w) (a.mark w)) x
theorem safe (a:Design p) (ht:Moor (codeP p)) (hv:Ascend.score p=0) (hL:0<L):
    ∀ᶠw in 𝓝 (codeP p),Safe a w L:=by
  obtain ⟨R,k,_⟩:=ht
  let g:Scene p (vertex p):=⟨a.mark,a.point,a.reg,a.solved⟩
  have hK:Dock (param (codeP p)) (a.mark (codeP p)) R:=by simpa [a.point] using k
  have hw: (param (codeP p)).field.trace (a.mark (codeP p))=0:=by simpa [a.point] using a.weak.rest.weak
  have ha:Dock p (vertex p) R:=by simpa only [Shelf.recover] using k
  have hP:∀ᶠw in 𝓝 (codeP p),∀x∈Icc L R,Cross (param w) (a.mark w) x→0<deriv (Δ (param w) (a.mark w)) x:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have hr:=ha.stem x ⟨hL.trans_le hx.1,hx.2⟩
    have hg:AnalyticAt ℝ g.gap (codeP p,x):=(g.reg ha.toSun hr ha.zero).1
    by_cases E:Δ p (vertex p) x=0
    swap
    · have hh:=hg.continuousAt.eventually_ne (by simpa using E : g.gap (codeP p,x)≠0)
      exact hh.mono fun _ he h=>(he (sub_eq_zero.mpr h.fix)).elim
    have hs:Cross p (vertex p) x:=⟨ha.zero,ha.pos,hr,sub_eq_zero.mp E⟩
    have hh:0<g.slope (codeP p,x):=(g.slope_here hg).symm.trans_gt (Stream.Rill.eq_hot a.weak.rest a.weak.angle hv hs)
    have hc:ContinuousAt g.slope (codeP p,x):=hg.fderiv.continuousAt.clm_apply continuousAt_const
    filter_upwards [hc.eventually_mem (Ioi_mem_nhds hh),hg.eventually_analyticAt] with w hu hs _
    exact (g.slope_eq hs.differentiableAt).trans_gt hu
  filter_upwards [hK.near a.reg hw,a.solved,hP] with w h hw hu
  exact ⟨R,h hw,fun x hx he=>hu _ ⟨hx,((h hw).free _ he).le⟩ he⟩
theorem Safe.hard {a:Design p} (h:Safe a v L) (hv:v.2.2.2<0)
    (hx:∀x∈Ioc 0 L,Cross (param v) (a.mark v) x→0<deriv (Δ (param v) (a.mark v)) x):Rig 1 true (param v):=by
  obtain ⟨R,h,hp⟩:=h
  have ht:=h.toGood.heat (b:=true) h.upper h.zero (by rw [height_eq h.range,Shelf.height_form];exact hv)
  exact rig h ht (fun x hu=>(le_total x L).elim (fun h=>hx _ ⟨hu.ray.pos,h⟩ hu) (fun h=>hp _ h hu))
end Cove

end Zephyr
end Chambers.Ascend.Dune

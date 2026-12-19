import AscendDuneLoad261
import AscendDuneChannelLine261
import AscendValeTest261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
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
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Load
open Joint
open Motion (col)
variable {d : Base}

def light (c:Params) (x y:ℝ) (hx:∀r,0<r→0<x*r+y) :
    Driver c (0,(0,x,y)) where
  shift r := x*r+y
  smooth _ _ := by fun_prop
  positive := hx
  correction _ := 0
  rate _ _ := by
    apply (hasDerivAt_const _ (0:ℝ)).congr_deriv
    dsimp [Joint.Regular.vector,FourCycles.wedge];ring

structure Thread (c:Params) (m:Plane) where
  mark:Base→Plane
  point:mark (base c)=m
  smooth:AnalyticAt ℝ mark (base c)
  solved:∀ᶠv in 𝓝 (base c),(fit c v).field.eval (mark v)=0

theorem thread (h:Sun c) (hy:0<m.2) (he:c.field.eval m=0) (hv:0<c.field.det m):
    Nonempty (Thread c m):=by
  let b:=Basin.code c
  obtain ⟨a,ha,hk,hr,_⟩:=Basin.Vale.branch (v:=b) (by change 0<1+2*c.q;linarith [h.left]) hy he hv
  have hd:AnalyticAt ℝ (fun u:Base=>((c.q,c.C),u)) (base c):=analyticAt_const.prod analyticAt_id
  exact ⟨⟨_,ha,hk.comp hd,hd.continuousAt.eventually hr⟩⟩

namespace Thread
variable (h:Thread c m)
def val (u:Point):=Δ (fit c u.2) (h.mark u.2) u.1
@[simp] theorem here (x:ℝ):h.val (x,base c)=Δ c m x:=by simp [val,h.point]
theorem reg (hx:HasRay c.field m x) (hm:c.field.eval m=0):
    AnalyticAt ℝ h.val (x,base c) ∧ ∀ᶠu:Point in 𝓝 (x,base c),
    HasRay (fit c u.2).field (h.mark u.2) u.1:=by
  rw [←h.point] at hx hm
  exact regular_ray (fit_reg c).contDiffAt.analyticAt h.smooth hx hm
theorem band (hx:Duets.Span c m x y) (hm:c.field.eval m=0):
    ∀ᶠu in 𝓝 (base c),Duets.Span (fit c u) (h.mark u) x y:=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hh:ContinuousAt (fun a:Base×ℝ=>(a.2,a.1)) (base c,t):=continuousAt_snd.prodMk continuousAt_fst
  exact hh.eventually (h.reg (hx _ ht) hm).2
theorem push (hc:Sun c) (hx:Cross c m x) (hd:deriv (Δ c m) x=0)
    (a:Driver c (0,d)):0<col h.val (0,d) (x,base c):=by
  have hu := (h.reg hx.ray hx.zero).1
  have hr:col h.val rad (x,base c)=0:=by
    rw [←radial (D:=h.val) hu.differentiableAt]
    simpa only [here] using hd
  have he:Cross c (h.mark (base c)) x:=h.point.symm ▸ hx
  have h₀:gapD c h.mark (loc c x)=0:=sub_eq_zero.mpr he.fix
  obtain ⟨w⟩:=raw h.smooth he.pos he.zero he.ray h₀
  obtain ⟨q,hq⟩:=w.regular hc.range
  exact positive hq hc rfl a h₀ hr
end Thread
end Load
end Chambers.Ascend.Dune

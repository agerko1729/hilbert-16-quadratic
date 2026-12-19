import AscendDuneLoomFold261
import AscendDuneLoomRoad261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

open scoped ContDiff
variable {a:Scene p m}
def map (p:Params) (u:Base):=codeP (fit p u)
@[simp] theorem map_origin (p:Params):map p (Ascend.base p)=codeP p:=rfl
theorem map_reg (p:Params) (u:Base):AnalyticAt ℝ (map p) u:=by
  have hr:ContDiff ℝ ω (map p):=by unfold map Shelf.code Ascend.height ceiling fit Params.t Ascend.base;dsimp;fun_prop
  exact hr.contDiffAt.analyticAt
def Scene.thread (a:Scene p m):Thread p m where
  mark:=a.mark ∘ map p
  point:=a.point
  smooth:=a.smooth.comp_of_eq (map_reg p _) rfl
  solved:=by
    have he:=a.solved
    rw [←map_origin p] at he
    filter_upwards [(map_reg p _).continuousAt.eventually he] with v hv
    simpa [map,Function.comp_def] using hv
theorem Scene.thread_eq (a:Scene p m) (v:Point):a.thread.val v=a.gap (map p v.2,v.1):=by
  simp [Scene.thread,Scene.gap,Load.Thread.val,map]

theorem Fold.velocity (k:Fold a x) (h:Bend p m x) {g:ℝ→Base}{d:Base}
    (hd:HasDerivAt g d t) (hg:g t=Ascend.base p):
    HasDerivAt (fun y=>k.value (map p (g y))) (col a.thread.val (0,d) (loc p x)) t:=by
  let v:=map p ∘ g
  have hv:v t=codeP p:=by simp [v,hg]
  have hD: DifferentiableAt ℝ v t:=(map_reg p _).differentiableAt.comp t hd.differentiableAt
  have hr: DifferentiableAt ℝ (k.turn ∘ v) t:=by
    have he:DifferentiableAt ℝ k.turn (v t):=by rw [hv];exact k.smooth.differentiableAt
    exact he.comp t hD
  let b:=deriv (k.turn ∘ v) t
  let q:=fun y=>(k.turn (v y),g y)
  have hh:HasDerivAt q (b,d) t:=hr.hasDerivAt.prodMk hd
  have he:q t=(x,Ascend.base p):=by simp only [q,hv,hg,k.base]
  have hA:AnalyticAt ℝ a.thread.val (x,Ascend.base p):=(a.thread.reg h.edge.ray h.edge.zero).1
  have hT:=hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t hh he.symm
  have hs:col a.thread.val rad (x,Ascend.base p)=0:=by
    rw [←radial hA.differentiableAt]
    simpa only [Load.Thread.here] using h.flat
  have hF:a.thread.val ∘ q=(fun y=>k.value (map p (g y))):=by
    funext y;exact a.thread_eq (q y)
  rw [hF] at hT
  apply hT.congr_deriv
  have ht:(b,d)=(0,d)+b • rad:=by simp [rad]
  unfold col loc at *
  rw [ht,map_add,map_smul,hs,smul_zero,add_zero]

theorem vertical_eq (t:ℝ):map p (p.A,p.e,p.j+t)=vertical (codeP p) t:=by
  unfold map fit vertical key put Shelf.code Ascend.height ceiling base Params.t
  dsimp;congr 3;ring
theorem Fold.passes (k:Fold a x) (h:Bend p m x):
    0<deriv (k.value ∘ vertical (codeP p)) 0:=by
  let g:=fun t:ℝ=>(p.A,p.e,p.j+t)
  have hd:HasDerivAt g (0,0,1) 0:=(hasDerivAt_const ..).prodMk ((hasDerivAt_const ..).prodMk ((hasDerivAt_id' 0).const_add p.j))
  have he:g 0=Ascend.base p:=by simp [g,Ascend.base]
  have hh:=k.velocity h hd he
  simp only [g,vertical_eq] at hh
  exact hh.deriv.trans_gt (a.thread.push (sky h.side) h.edge h.flat (Load.light _ 0 1 (by simp)))
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune

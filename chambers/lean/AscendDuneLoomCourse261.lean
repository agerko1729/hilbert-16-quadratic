import AscendDuneLoomVel261
import AscendDuneLoomRig261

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
variable {a:Scene p m} {k:Fold a x} (r:Road k.value (codeP p))
variable {i b:ℝ} {z:Base×ℝ}
local notation "bp"=>Ascend.base
open Shelf (forcing label scale offset)

theorem range_reg (h:Bend p m x):AnalyticAt ℝ (heightP r i b) (bp p,0):=
  k.smooth.comp_of_eq (smooth r h) (initial r h)
theorem mark_reg (h:Bend p m x):AnalyticAt ℝ (spot r i b) (bp p,0):=
  a.smooth.comp_of_eq (smooth r h) (initial r h)
theorem course (h:Bend p m x) (hi:i≠0):
    ∀ᶠz in 𝓝 (bp p,0),
      let q:=pointP r i b z
      let d:=velocity r i b z
      Track (fun t=>pointP r i b (z.1,t)) d 1 z.2 ∧
      d.1=i ∧ d.2.1=i/q.direction.A*q.direction.e+b*Shelf.scale q q.A ∧
      ∀a:Scene q (spot r i b z),col a.thread.val (0,d) (loc q (heightP r i b z))=0:=by
  filter_upwards [(act_reg r h).eventually_analyticAt,(range_reg r h).eventually_analyticAt,
    eventually_eventually_nhds.mpr (bends r h)] with z hV hR hs
  let q:=pointP r i b z
  have hv:=vel r hV.differentiableAt
  have hA:=vel_A r hV.differentiableAt
  have hF:=hs.self_of_nhds
  have hd:HasDerivAt (fun t=>action r i b (z.1,t)) ((1:ℝ) • velocity r i b z) z.2:=by rwa [one_smul]
  refine ⟨⟨fun _=>rfl,fun _=>rfl,hA.trans_ne hi,zero_lt_one,hd.fst,hd.snd.fst,hd.snd.snd⟩,
    hA,vel_e r hV.differentiableAt hF.side (room_pos hF) (source hF),fun a=>?_⟩
  obtain ⟨k⟩:=fold hF a
  have ht:ContinuousAt (fun t=>(z.1,t)) z.2:=continuousAt_const.prodMk continuousAt_id
  have hG:ContinuousAt (fun t=>heightP r i b (z.1,t)) z.2:=hR.continuousAt.comp (g:=heightP r i b) (f:=fun t=>(z.1,t)) (x:=z.2) ht
  exact k.tangent hF hv rfl hG rfl ((ht.eventually hs).mono (fun _ hx=>⟨_,hx⟩))

theorem course_seed (h:Bend p m x) (hi:i≠0):
    velocity r i b (bp p,0)=(pressure p a.thread.val x (i/p.direction.A) (b*Shelf.scale p p.A)).2:=by
  have hs:pointP r i b (bp p,0)=p:=by simp [pointP,acts r h]
  have hr:heightP r i b (bp p,0)=x:=by simp [heightP,initial r h,k.base]
  have hm:spot r i b (bp p,0)=m:=by simp [spot,initial r h,a.point]
  obtain ⟨_,hA,hE,hj⟩:=(course r (b:=b) h hi).self_of_nhds
  rw [hs] at hE hj
  rw [hr,hm] at hj
  apply equal_velocity h a.thread (hj a) _ hE
  rw [div_mul_cancel₀ _ (source h).ne'];exact hA

theorem kind (h:Bend p m x):
    ∀ᶠz in 𝓝 (bp p,0),0< iteratedDeriv 2 (Δ (pointP r i b z) (spot r i b z)) (heightP r i b z) * iteratedDeriv 2 (Δ p m) x:=by
  have he:=a.reg (sky h.side) h.edge.ray h.edge.zero
  have hs:AnalyticAt ℝ a.second (codeP p,x):=Motion.col_reg (Motion.col_reg he.1 _) _
  have hg:0<a.second (codeP p,x) * iteratedDeriv 2 (Δ p m) x:=by rw [←a.second_here he.1];exact mul_self_pos.mpr h.bent
  have ht:ContinuousAt (fun v=>a.second v*iteratedDeriv 2 (Δ p m) x) (codeP p,x):=hs.continuousAt.mul continuousAt_const
  have hq:Tendsto (fun z=>(routeP r i b z,heightP r i b z)) (𝓝 (bp p,0)) (𝓝 (codeP p,x)):=by
    have hr:heightP r i b (bp p,0)=x:=by simp [heightP,initial r h,k.base]
    exact (tends r h).prodMk_nhds (by simpa only [hr] using (range_reg r (i:=i) (b:=b) h).continuousAt.tendsto)
  filter_upwards [hq.eventually he.1.eventually_analyticAt,hq.eventually (ht.eventually_mem (Ioi_mem_nhds hg))] with z he hh
  rw [realize,spot,a.second_eq he];exact hh
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune

import AscendDuneStitchMax261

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

namespace Stitch
open Ends (Border)
local notation "bp"=>Ascend.base
local notation "turn"=>Channel.turn
local notation "duration"=>Channel.duration
variable {i :ℝ}

theorem swivel (h:Jointly n f p m x) (hr:Right p m x i):
    ∃q a r,Jointly n f q a r ∧ Right q a r i ∧ ¬obstacle q:=by
  by_cases hO:obstacle p
  swap; exact ⟨p,m,x,h,hr,hO⟩
  obtain ⟨a⟩:=bend_scene h.toBend
  obtain ⟨k⟩:=fold h.toBend a
  obtain ⟨r⟩:=road (k.reg h.toBend) (k.passes h.toBend).ne'
  let u:=codeP p
  let step:=fun q:ℝ=>put ((q,shellC p q),p.A,p.e) 0
  let g:=fun q=>r.inv (step q)
  have he:step p.q=route k.value u:=by
    have hC:shellC p p.q=p.C:=congrArg Params.C (swivel_orig (m:=m) h.side)
    unfold step route u;rw [k.zero h.toBend,hC];rfl
  have hq:=h.side.left
  have hk:=sub_pos.mpr h.side.right
  have hs:ContinuousAt step p.q:=by unfold step shellC put;fun_prop (disch:=positivity)
  have h₀:Tendsto step (𝓝 p.q) (𝓝 (route k.value u)):=by rw [←he];exact hs
  have hG:Tendsto g (𝓝 p.q) (𝓝 u):=by
    have hv:=r.smooth.continuousAt.tendsto.comp h₀
    rw [r.origin] at hv;exact hv
  have hT:Tendsto (k.pair ∘ g) (𝓝 p.q) (𝓝 (u,x)):=by
    have hv:=k.pair_reg.continuousAt.tendsto.comp hG
    rw [k.seed] at hv;exact hv
  have hD:AnalyticAt ℝ a.gap (u,x):=(a.reg h.still.toSun h.edge.ray h.edge.zero).1
  have hJ:ContinuousAt (fun v=>i*a.second v) (u,x):=continuousAt_const.mul
    (Motion.col_reg (Motion.col_reg hD ray) ray).continuousAt
  have hR:i*a.second (u,x)<0:=by rw [←a.second_here hD];exact hr
  have hN:∀ᶠq in 𝓝 p.q,Jointly n f (param (g q)) (a.mark (g q)) (k.turn (g q)) ∧
      Right (param (g q)) (a.mark (g q)) (k.turn (g q)) i:=by
    filter_upwards [hG.eventually h.near,hG.eventually (k.nearby h.toBend),h₀.eventually r.value,
      hT.eventually hD.eventually_analyticAt,hT.eventually (hJ.eventually_mem (Iio_mem_nhds hR))]
      with q hu hv he hA hh
    have hk:=hu _ _ (hv he)
    exact ⟨hk,by rw [←a.second_eq hA] at hh;exact hh⟩
  obtain ⟨q,hq,hN,hI⟩:=(eventually_mem_nhdsWithin.and (hN.filter_mono
    (show 𝓝[>] p.q≤𝓝 p.q from nhdsWithin_le_nhds))).exists
  let c:=param (g q)
  have hu:(c.q,c.C)=(q,shellC p q):=congrArg Prod.fst (r.key_eq (step q))
  obtain ⟨he,hC⟩:=Prod.mk.inj hu
  have ht:angularGap c=angularGap p:=by
    have hi:=gap_swivel (p:=p) (m:=m) (q:=q) (he ▸ hN.side.left) (he ▸ hN.side.right)
    unfold angularGap
    rw [he,hC];exact hi
  exact ⟨c,_,_,hN,hI,fun hc=>hq.ne' (he.symm.trans (obstacle_unique hc hO ht))⟩

theorem clear_max (h:Jointly n f p m x) (hr:Right p m x i) (j:ℝ):
    ∃p m x,¬obstacle p ∧ Nonempty (Border n f p m x i j):=by
  obtain ⟨q,a,r,h,hr,hk⟩:=swivel h hr
  obtain ⟨v,a,r,hv⟩:=Ends.maximum_fit h hr j
  exact ⟨fit q v,a,r,hk,hv⟩

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

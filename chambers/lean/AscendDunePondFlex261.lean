import AscendDunePondFloor261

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

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

namespace Pond
open Twig (Design Pole)
open Knit (stem Vars Graph frame)
open Squeeze (Sight)
local notation "DN"=>Knit.D
variable {u:Row}

variable {a:Scene p m}{k:Fold a x}(r:Road k.value (codeP p))

def Ready (z:Base×ℝ):Prop:=
  let q:=pointP r 1 0 z
  let d:=velocity r 1 0 z
  Track (fun t=>pointP r 1 0 (z.1,t)) d 1 z.2 ∧ Bend q (spot r 1 0 z) (heightP r 1 0 z) ∧
    ∀f,Touch 2 false f (codeP q)→Step q (spot r 1 0 z) (heightP r 1 0 z) 1 0 d
theorem ready (h:Bend p m x) (hw:Sight p m):∀ᶠz in 𝓝 (bp p,0),Ready r z:=by
  have ht:Tendsto (fun z=>(Loom.routeP r 1 0 z,spot r 1 0 z)) (𝓝 (bp p,0)) (𝓝 (codeP p,m)):=by
    have he:=((smooth (i:=1) (b:=0) r h).continuousAt.prodMk (mark_reg (i:=1) (b:=0) r h).continuousAt).tendsto
    simpa only [spot,initial r h,a.point] using he
  filter_upwards [ht.eventually (hw.near h.good.toSun),course (i:=1) (b:=0) r h one_ne_zero,
    bends (i:=1) (b:=0) r h] with z hk hG hB
  rw [←realize] at hk
  exact ⟨hG.1,hB,fun f hf=>⟨hB,Squeeze.passes hB hk hf _,hG.2.1,hG.2.2.1,hG.2.2.2⟩⟩
theorem ride {v:Base} (h₀:Jointly 2 f (pointP r 1 0 (v,0)) (spot r 1 0 (v,0)) (heightP r 1 0 (v,0)))
    (h:∀t∈Icc 0 T,Ready r (v,t)):
    ∀t∈Icc 0 T,Jointly 2 f (pointP r 1 0 (v,t)) (spot r 1 0 (v,t)) (heightP r 1 0 (v,t)):=by
  let g:=fun t=>pointP r 1 0 (v,t)
  let m:=fun t=>spot r 1 0 (v,t)
  let x:=fun t=>heightP r 1 0 (v,t)
  apply Duets.forever (Q:=fun t=>Jointly 2 f (g t) (m t) (x t)) h₀
  · intro t ht hJ
    filter_upwards [((h _ ht).1.code).eventually hJ.near] with s hs hS
    rw [Shelf.recover] at hs
    exact hs (m s) (x s) (h _ hS).2.1
  intro t ht hJ
  obtain ⟨hG,hB,hK⟩:=h t (Ioc_subset_Icc_self ht)
  have hh:∀ᶠs in 𝓝[<] t,Jointly 2 f (g s) (m s) (x s):=by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    exact hJ _ (Ioo_subset_Ico_self hs)
  have hf:Touch 2 false f (codeP (g t)):=(touch_closed 2 false f).mem_of_tendsto
    (hG.code.tendsto.mono_left nhdsWithin_le_nhds) (hh.mono (fun _ hs=>hs.touch))
  have hU:=hK f hf
  exact ⟨hB,clears (f:=f) hU hG (hh.frequently.mono (fun _ he=>⟨_,_,he⟩)),hf⟩
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

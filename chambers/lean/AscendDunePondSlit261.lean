import AscendDunePondPin261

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

theorem pane_key (u:Row) (v:Base) (x:ℝ) (he:key u.1=fieldKey v x):pane u=v:=by
  obtain ⟨⟨⟨q,C⟩,A,e,j⟩,r⟩:=u
  change ((q,C),A,e)=((v.1,v.2.1),x,Shelf.forcing (form v) x v.2.2) at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩:=he
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (Shelf.forcing (form v) _ _-Shelf.offset (form v)*(1-A))/Shelf.scale (form v) A=v.2.2
  simp [Shelf.forcing,(Shelf.scale_pos (form v) A).ne']
theorem spreads (h:Jointly 2 f p m x) {S:Set Row} (hs:S∈𝓝 (pt p x)):
    ∀ᶠv in 𝓝 (markL p),∃w∈S,w∈land f ∧ pane w=v:=by
  obtain ⟨a⟩:=bend_scene h.toBend
  obtain ⟨k⟩:=fold h.toBend a
  obtain ⟨r⟩:=road (k.reg h.toBend) (k.passes h.toBend).ne'
  let F:=fun v:Base=>put (fieldKey v p.A) 0
  let G:=r.inv ∘ F
  have he:F (markL p)=Loom.route k.value (codeP p):=by
    simp [F,Loom.route,k.zero h.toBend]
  have hv:Tendsto F (𝓝 (markL p)) (𝓝 (Loom.route k.value (codeP p))):=by
    have hu:ContinuousAt (fun v:Base=>fieldKey v p.A) (markL p):=
      (key_reg h.still.toSun (room_pos h.toBend)).continuousAt.comp
        (f:=fun v:Base=>(v,p.A)) (continuousAt_id.prodMk continuousAt_const)
    rw [←he];apply ContinuousAt.tendsto
    exact hu.fst.prodMk (hu.snd.fst.prodMk (hu.snd.snd.prodMk continuousAt_const))
  have hg:Tendsto G (𝓝 (markL p)) (𝓝 (codeP p)):=by
    have hu:=r.smooth.continuousAt.tendsto.comp hv
    rw [r.origin] at hu;exact hu
  have hw:Tendsto (k.pair ∘ G) (𝓝 (markL p)) (𝓝 (pt p x)):=by
    have hh:=k.pair_reg.continuousAt.tendsto.comp hg;rw [k.seed] at hh;exact hh
  filter_upwards [hw.eventually hs,hg.eventually h.near,hg.eventually (k.nearby h.toBend),hv.eventually r.value]
    with v hs hg hk hr
  have hB:=hk (show k.value (G v)=0 from hr)
  refine ⟨k.pair (G v),hs,⟨_,hg _ _ hB⟩,pane_key _ _ p.A ?_⟩
  exact r.key_eq (F v)
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

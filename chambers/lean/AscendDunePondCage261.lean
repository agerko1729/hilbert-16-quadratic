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

open FourCycles.Confinement (Signed)
variable {a:Design p} {H:Signed (field (model p)) (vertex p)}
variable (s:Graph (DN (a.gap H)) (stem p))

local notation "inside"=>_root_.interior
structure Tray (f:Coeff) where
  S:Set Row
  fixed:IsCompact S
  root:pt p 0∈inside S
  area:∀u∈S,∀ᶠw in 𝓝 u,Domain s w
  roomA:∀u∈S,0<room (param u.1) (A u)
  cap:∀u∈S,u∈levelS p→p.A≤A u→u∈closure (land f)→u=pt p 0
  uniqueP:∀u∈S,∀v∈S,Up (param u.1)→Up (param v.1)→pane u=pane v→param u.1=param v.1
theorem tray (h:Up p) (f:Coeff):Nonempty (Tray s f):=by
  obtain ⟨g,hg⟩:=chart h
  have he:0<room (param (pt p 0).1) (A (pt p 0)):=h.clear le_rfl
  have ht:=(domain s h).eventually_nhds.and ((reg_room.continuousAt.eventually_mem (Ioi_mem_nhds he)).and
    ((pin (f:=f) h s).and hg))
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp ht
  let S:=Metric.closedBall (pt p 0) (r/2)
  have hv {u:Row} (hu:u∈S):=hR (Metric.closedBall_subset_ball (half_lt_self hr) hu)
  exact ⟨⟨S,isCompact_closedBall _ _,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (half_pos hr)),
    fun _ hu=>(hv hu).1,fun _ hu=>(hv hu).2.1,fun _ hu=>(hv hu).2.2.1,
    fun u hu v hw hs ht he=>identifies hs ht he
      (((hv hu).2.2.2 hs).symm.trans ((congrArg g he).trans ((hv hw).2.2.2 ht)))⟩⟩
variable {s}
namespace Tray
variable (h:Tray s f)
include h
theorem reg (hu:u∈h.S):ContinuousAt pane u:=
  pane_reg (h.area u hu).self_of_nhds.good.toSun (h.roomA u hu)
def Fits (v:Row):Prop:=v∈inside h.S ∧
  ∀u∈h.S,u∈closure (land f)→pane u=pane v→A v≤A u→u∈inside h.S
theorem fits:∀ᶠv in 𝓝 (pt p 0),h.Fits v:=by
  apply (show ∀ᶠv in 𝓝 (pt p 0),v∈inside h.S from isOpen_interior.mem_nhds h.root).and
  apply h.fixed.eventually_forall_of_forall_eventually
  intro u hu
  by_cases he:u∈inside h.S
  · exact (continuousAt_snd.eventually_mem (isOpen_interior.mem_nhds he)).mono (fun _ h _ _ _=>h)
  have hf:¬∃ᶠz:Row×Row in 𝓝 (pt p 0,u),z.2∈closure (land f) ∧ pane z.2=pane z.1 ∧ A z.1≤A z.2:=by
    intro hh
    obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp (mem_closure_iff_frequently.mpr hh)
    have h₁:=isClosed_closure.mem_of_tendsto ht.snd_nhds (Eventually.of_forall (fun n=>(hv n).1))
    have h₂:pane u=pane (pt p 0):=tendsto_nhds_unique ((h.reg hu).tendsto.comp ht.snd_nhds)
      (((h.reg (interior_subset h.root)).tendsto.comp ht.fst_nhds).congr' (Eventually.of_forall (fun n=>(hv n).2.1.symm)))
    have h₃:A (pt p 0)≤A u:=le_of_tendsto_of_tendsto (regA.continuousAt.tendsto.comp ht.fst_nhds)
      (regA.continuousAt.tendsto.comp ht.snd_nhds) (Eventually.of_forall (fun n=>(hv n).2.2))
    exact he ((h.cap _ hu (h₂.trans (pane_pt p 0)) h₃ h₁).symm ▸ h.root)
  exact (not_frequently.mp hf).mono (fun _ e e₁ e₂ e₃=>(e ⟨e₁,e₂,e₃⟩).elim)
end Tray
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

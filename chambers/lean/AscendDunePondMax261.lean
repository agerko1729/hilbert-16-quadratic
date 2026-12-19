import AscendDunePondCage261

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
variable {s}
namespace Tray
variable (h:Tray s f) {v:Row}
include h

def bed (v:Row):Set Row:={u|u∈h.S ∧ u∈land f ∧ pane u=pane v}
theorem maximal (hv:h.Fits v) (hg:v∈land f):
    ∃u∈closure (h.bed v),u∈inside h.S∧ pane u=pane v ∧ Up (param u.1) ∧ u.2=0:=by
  have hs:closure (h.bed v)⊆h.S:=closure_minimal (fun _ hu=>hu.1) h.fixed.isClosed
  have hk:=h.fixed.of_isClosed_subset isClosed_closure hs
  have hx:v∈h.bed v:=⟨interior_subset hv.1,hg,rfl⟩
  obtain ⟨u,hu,hm⟩:=hk.exists_isMaxOn ⟨v,subset_closure hx⟩ regA.continuousOn
  let c:=param u.1
  have hh:u∈closure (land f):=closure_mono (fun _ h=>h.2.1) hu
  have he:pane u=pane v:=by
    obtain ⟨z,hz,ht⟩:=mem_closure_iff_seq_limit.mp hu
    exact tendsto_nhds_unique ((h.reg (hs hu)).tendsto.comp ht)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(hz n).2.2.symm)))
  have hI:=hv.2 _ (hs hu) hh he (hm (subset_closure hx))
  have hd:=h.area _ (hs hu)
  have hw:=Domain.cluster hd hh
  have hk:bud f c u.2:=by rwa [bud,point]
  rcases hk.radius.eq_or_lt with hz|hz
  · exact ⟨u,hu,hI,he,hd.self_of_nhds.zero hw hz.symm,hz.symm⟩
  have hB:=hd.self_of_nhds.strong hw hz hh
  have hC:pt c u.2∈closure (land f ∩ levelS c):=by
    rw [point]
    exact closure_mono (show h.bed v⊆land f∩levelS c from fun _ hj=>⟨hj.2.1,hj.2.2.trans he.symm⟩) hu
  have hW:h.S∈𝓝 (pt c u.2):=by rw [point];exact mem_interior_iff_mem_nhds.mp hI
  obtain ⟨w,⟨hw,he'⟩,hW,hP⟩:=ascend hB hd.self_of_nhds.sight hW hC
  exact (hP.not_ge (hm (subset_closure (show w∈h.bed v from ⟨hW,hw,he'.trans he⟩)))).elim
theorem orchard_limit (hu:u∈closure (h.bed v)) (he:pane u=pane v) (hw:Up (param u.1)):Fruit f (param u.1):=by
  let p:=param u.1
  let S:= {w:Base|Stays 2 false f (fit p w)}
  change ∃ᶠw in 𝓝 (bp p),w∈S
  rw [←mem_closure_iff_frequently]
  obtain ⟨z,hz,ht⟩:=mem_closure_iff_seq_limit.mp hu
  apply isClosed_closure.mem_of_tendsto ((base_cont hw.left).tendsto.comp ht.fst_nhds)
  apply Eventually.of_forall
  intro n
  obtain ⟨m,hm⟩:=(hz n).2.1
  have hh:=((hz n).2.2.trans he.symm)
  have hq:(z n).1.1=(p.q,p.C):=congrArg (fun x:Base=>(x.1,x.2.1)) hh
  have hk:=orchard hm
  rw [←fixed_fit hq] at hk
  exact mem_closure_iff_frequently.mpr hk
theorem yield (hv:h.Fits v) (hg:v∈land f):
    ∃q,pt q 0∈inside h.S ∧ markL q=pane v ∧ Up q ∧ bud f q 0 ∧ Fruit f q:=by
  obtain ⟨u,hu,hS,he,hq,hz⟩:=h.maximal hv hg
  have hi:pt (param u.1) 0=u:=by rw [←hz,point]
  refine ⟨param u.1,by rwa [hi],he,hq,?_,h.orchard_limit hu he hq⟩
  rw [bud,hi];exact closure_mono (fun _ h=>h.2.1) hu
end Tray
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

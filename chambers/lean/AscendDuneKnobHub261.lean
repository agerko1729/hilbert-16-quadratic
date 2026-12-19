import AscendDuneKnobRim261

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

namespace Knob
open scoped ContDiff
open FlatSheet (axis coords signs Mark)
open Shelf (grade label forcing)
variable (a:Mark p) (H:Signed (field (model p)) (vertex p)) {u:Point}
local notation "oP" => Joint.loc

local notation "htP"=>Ascend.height
variable {a H}{b:ℝ}{S:Set Point}{v:Point}
local notation "coreS"=>_root_.interior

variable {j:Pointed f p (-1)}
namespace Basin
variable (h:Basin j a H b S v)
theorem hub (hu:u∈closure h.land):u∈coreS S ∧ Bend (fit p u.2) (a.map u.2) u.1 ∧ Right (fit p u.2) (a.map u.2) u.1 (-1):=by
  obtain ⟨q,hq,hQ⟩:=mem_closure_iff_seq_limit.mp hu
  have hx:=h.inner hu
  obtain ⟨hG,hB,hV⟩:=h.offer u hx
  have hr:=hV.self_of_nhds
  have ht:=hr.smooth.continuousAt
  have hD:Continuous (fun v:Point=>htP p v.2):=by unfold Ascend.height ceiling;fun_prop
  have ha:=AC.continuousAt.tendsto.comp hQ
  have hL:= (LC j hB.small.le).tendsto.comp hQ
  have hk:= (BC (b:=b) j hB.small.le).tendsto.comp hQ
  have hz (n:ℕ):=h.bounds (hq n)
  have hi:Cone p b u v:=⟨le_of_tendsto ha (Eventually.of_forall (fun n=>(hz n).1.low)),
      le_of_tendsto hL (Eventually.of_forall (fun n=>(hz n).1.high)),
      ge_of_tendsto hk (Eventually.of_forall (fun n=>(hz n).1.step))⟩
  have hN:0≤u.1:=ge_of_tendsto hQ.fst_nhds (Eventually.of_forall (fun n=>(hz n).1.pos))
  have hP:0≤htP p u.2:=ge_of_tendsto (hD.continuousAt.tendsto.comp hQ) (Eventually.of_forall (fun n=>(hz n).1.nonneg))
  have he:normGap a H u=0:=tendsto_nhds_unique (ht.tendsto.comp hQ)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(hz n).1.unit.symm)))
  have hh:col (normGap a H) rad u=0:=tendsto_nhds_unique ((Motion.col_reg hr.smooth _).continuousAt.tendsto.comp hQ)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(hz n).2.1.symm)))
  have hf:Touch 1 false f (map p u.2):=(touch_closed 1 false f).mem_of_tendsto
    ((map_reg p _).continuousAt.tendsto.comp hQ.snd_nhds) (Eventually.of_forall (fun n=>(hz n).2.2))
  have hW:p.A≤A u:=ge_of_tendsto ha (Eventually.of_forall (fun n=>(hz n).1.left))
  have hA:=h.offer _ h.inside
  obtain ⟨m,hJ⟩:=h.initial
  have hS:grade (fit p u.2)<0:=(monotone h.inc hB hA.2.1 hi).trans_lt (hA.2.2.self_of_nhds.bend hJ).1
  exact ⟨h.locked _ hx ⟨hi,hW,hN,hP,he⟩,hr.strong hf hN hP hS he hh⟩
end Basin

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

import AscendDuneKnobCage261
import AscendDuneKnobCore261
import AscendDuneKnobGuide261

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

theorem side_neg (j:Pointed f p i) (a:Mark p) (H:Signed (field (model p)) (vertex p)):i= -1:=by
  let g:=Spur.Wheel.seq j.toBorder
  obtain ⟨n,hn⟩:=((Spur.Wheel.near_seq j.toBorder).eventually (isles a H j)).exists
  have he:=j.data n
  have hh:=hn.high he.toRed he.touch he.flat
  have ht:=neg_of_mul_neg_left (j.kind n) hh.le
  exact j.index.resolve_left (fun he=>by rw [he] at ht; norm_num at ht)

structure Basin (j:Pointed f p (-1)) (a:Mark p) (H:Signed (field (model p)) (vertex p))
    (b:ℝ) (S:Set Point) (v:Point):Prop where
  size:0<b
  inc:Increasing p b
  compact:IsCompact S
  inside:v∈S
  offer:∀u∈S,Guide (E:=j.E) a H b u ∧ NearBy p b u ∧ ∀ᶠw in 𝓝 u,Isles a H w
  locked:∀u∈S,Cage a H b v u→u∈coreS S
  initial:∃m,Jointly 1 f (fit p v.2) m v.1
  floor:j.E≤L p v
variable {j:Pointed f p (-1)}
theorem basin (j:Pointed f p (-1)) (a:Mark p) (H:Signed (field (model p)) (vertex p)):
    ∃b S v,Basin j a H b S v:=by
  obtain ⟨b,hb,hP,hD⟩:=offers a H j
  let z:=loc p 0
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp hD
  let S:=Metric.closedBall z (r/2)
  have hS:IsCompact S:=isCompact_closedBall _ _
  have ho:z∈coreS S:=mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (half_pos hr))
  have hu:∀u∈S,Guide (E:=j.E) a H b u ∧ NearBy p b u ∧ ∀ᶠw in 𝓝 u,Isles a H w:=
    fun _ h=>hR (Metric.closedBall_subset_ball (half_lt_self hr) h)
  have hK:=cages (b:=b) a H j hS (fun u h=>⟨(hu _ h).2.2.self_of_nhds,(hu _ h).2.1.small.le⟩) ho
  let g:=Spur.Wheel.seq j.toBorder
  obtain ⟨n,hn,hK⟩:=((Spur.Wheel.near_seq j.toBorder).eventually
    ((show ∀ᶠv in 𝓝 (loc p 0),v∈S from mem_interior_iff_mem_nhds.mp ho).and hK)).exists
  exact ⟨b,S,g n,hb,hP,hS,hn,hu,hK,⟨_,j.data n⟩,j.label_lim n⟩

namespace Basin
variable (h:Basin j a H b S v)
def land (_h:Basin j a H b S v):Set Point:={u|u∈S ∧ Cone p b u v ∧ j.E≤L p u ∧ ∃m,Jointly 1 f (fit p u.2) m u.1}
include h
theorem begins:v∈h.land:=⟨h.inside,Cone.refl v,h.floor,h.initial⟩
theorem bounds (hu:u∈h.land):Cage a H b v u ∧ col (normGap a H) rad u=0 ∧ Touch 1 false f (map p u.2):=by
  obtain ⟨hu,hr,hE,m,hJ⟩:=hu
  have hW:=(h.offer _ hu).2.2.self_of_nhds
  have hh:=hW.high hJ.toRed hJ.touch hJ.flat
  have ha:=j.max u.2 ⟨hE,m,u.1,hJ,by simpa [Right]⟩
  have he:p.A≤A u:=by simpa [A] using ha
  exact ⟨⟨hr,he,hJ.edge.ray.pos.le,(hW.bend hJ).2.le,hW.hit hJ.edge⟩,hW.flat hJ,hJ.touch⟩
theorem inner:closure h.land⊆S:=closure_minimal (fun _ hx=>hx.1) h.compact.isClosed
theorem minimum:∃u∈closure h.land,∀w∈h.land,A u≤A w:=by
  obtain ⟨u,hu,hh⟩:=(h.compact.of_isClosed_subset isClosed_closure h.inner).exists_isMinOn
    ⟨_,subset_closure h.begins⟩ AC.continuousOn
  exact ⟨u,hu,fun _ he=>hh (subset_closure he)⟩
end Basin

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

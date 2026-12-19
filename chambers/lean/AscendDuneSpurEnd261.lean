import AscendDuneSpurPeak261
import AscendDuneSpurAttach261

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

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

open Ends (Border)
open Wheel (Prong)
theorem down (h:Prong f):∃p m x,Jointly 1 f p m x ∧ Right p m x 1:=by
  obtain ⟨p,m,x,j,hc,ht⟩:=h
  obtain ⟨_,hB⟩:=j.toRed.box j.side j.beta.le
  have hG:=box_good hB j.side (j.toRed.short hB)
  have hL:LowerHard p:=fun _ _ hg he hy hs=>hB.back hg he hy hs
  have hs:Still p m:=⟨hG,hc,j.edge.zero,j.edge.pos⟩
  have hg:Top p:=by simpa using Channel.shelter (by simpa using hG) (by simpa using hL) ht
  obtain ⟨a⟩:=j.spot
  obtain ⟨l,k,hl,hh⟩:=Wheel.choose j a hG ht (.inl rfl)
  have hv:Tendsto (fun u=>codeP (Wheel.paramP k u)) (𝓝 (loc p x)) (𝓝 (codeP p)):=
    (map_reg p _).continuousAt.tendsto.comp (Wheel.tends k j).snd_nhds
  obtain ⟨T,hT,hW⟩:=Wheel.duration (hh.and (hv.eventually (Close.adheres j hs hg ht)))
  have hM:=hW.self_of_nhds
  obtain ⟨_,hJ⟩:=Wheel.elevation k j hT (fun _ h=>(hM _ h).1.1)
  obtain ⟨⟨hI,_⟩,hK⟩:=hM T ⟨hT.le,le_rfl⟩
  rw [Shelf.recover] at hK
  have hD:=hI.second.trans_lt hJ
  exact ⟨_,_,_,hK _ _ (Wheel.bent k hI hJ.ne) hD,by simpa [Right] using hD⟩

def Coast (f:Coeff):Prop:=∃p m x i,Nonempty (Border 1 f p m x i i) ∧ p.field.trace m=0
theorem coast (h:Hitch f p m x):Coast f:=by
  have hu {p:Params} {m:Plane} {x:ℝ} (h:Jointly 1 f p m x) (hr:Right p m x 1):Coast f:=by
    obtain ⟨p,m,x,⟨v⟩⟩:=Ends.maximum h hr 1
    exact ⟨p,m,x,1,⟨v⟩,Wheel.weak_max v⟩
  have hw (h:Prong f):Coast f:=by
    obtain ⟨p,m,x,k,ht⟩:=down h
    exact hu k ht
  rcases lt_trichotomy (iteratedDeriv 2 (Δ p m) x) 0 with he|he|he
  · exact hu (jointly h he.ne) (by simpa [Right])
  · exact hw ⟨p,m,x,⟨⟨h.edge,h.flat.ge,h.hot⟩,h.toSun.large h.angle,h.away,h.flat,he⟩,h.safe,h.touch⟩
  have hr:Right p m x (-1):=by simpa [Right]
  obtain ⟨p,m,x,⟨v⟩⟩:=Ends.maximum (jointly h he.ne') hr (-1)
  exact (Wheel.weak_min v).elim (fun hh=>⟨p,m,x,-1,⟨v⟩,hh⟩) hw
theorem ordered_of_weak
    (h:∀f p m x i (w:Border 1 f p m x i i),p.field.trace m=0→circuit (model p)→Balance.Home false f):
    Ordered 1 false true:=by
  apply Arch.ordered_of_hitch
  intro f p m x hh
  obtain ⟨p,m,x,i,⟨v⟩,ht⟩:=coast hh
  by_cases hc:circuit (model p)
  · exact h _ _ _ _ _ v ht hc
  exact Near.home ⟨⟨v.good,v.side.theta,(wide_vertex v.side v.zero v.hy ht).2,hc⟩,v.touch⟩

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

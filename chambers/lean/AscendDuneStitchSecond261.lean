import AscendDuneStitchAngle261
import AscendDuneStitchBeach261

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

open Spur.Wheel (Prong)
def Tip (f:Coeff):Prop:=∃p m x i,¬obstacle p ∧ (i=1∨ i= -1) ∧ Nonempty (Border 1 f p m x i i) ∧ p.field.trace m=0
theorem tip (h:Hitch f p m x):Tip f:=by
  have hu {p:Params} {m:Plane} {x:ℝ} (h:Jointly 1 f p m x) (hr:Right p m x 1):Tip f:=by
    obtain ⟨p,m,x,he,⟨v⟩⟩:=clear_max h hr 1
    exact ⟨p,m,x,1,he,.inl rfl,⟨v⟩,Spur.Wheel.weak_max v⟩
  have hw (h:Prong f):Tip f:=by
    obtain ⟨p,m,x,k,ht⟩:=Spur.down h
    exact hu k ht
  rcases lt_trichotomy (iteratedDeriv 2 (Δ p m) x) 0 with he|he|he
  · exact hu (jointly h he.ne) (by simpa [Right])
  · exact hw ⟨p,m,x,⟨⟨h.edge,h.flat.ge,h.hot⟩,h.toSun.large h.angle,h.away,h.flat,he⟩,h.safe,h.touch⟩
  have hr:Right p m x (-1):=by simpa [Right]
  obtain ⟨p,m,x,ho,⟨v⟩⟩:=clear_max (jointly h he.ne') hr (-1)
  exact (Spur.Wheel.weak_min v).elim (fun hh=>⟨p,m,x,-1,ho,.inr rfl,⟨v⟩,hh⟩) hw

structure Pointed (f:Coeff) (p:Params) (i:ℝ) extends Border 1 f p (vertex p) 0 i i where
  rest:Rest p
  flat:Hopf.first (model p) (vertex p)=0
  short₅:Focused.strength p<5
  index:i=1∨ i= -1
theorem Pointed.focus (h:Pointed f p i):Focused p:=⟨Arch.rest h.rest h.side.theta,h.rest.positive⟩

theorem ordered (h:∀f p i,Pointed f p i→Balance.Home false f):Ordered 1 false true:=by
  apply Arch.ordered_of_hitch
  intro f p m x hh
  obtain ⟨p,m,x,i,ho,hi,⟨v⟩,ht⟩:=tip hh
  obtain ⟨hm,ha⟩:=wide_vertex v.side v.zero v.hy ht
  subst m
  by_cases hc:circuit (model p)
  swap; exact Near.home ⟨⟨v.good,v.side.theta,ha,hc⟩,v.touch⟩
  rcases lt_or_ge (Ascend.score p) 0 with he|he
  · exact low v.good ha v.side.theta he v.touch
  have a:=v.good.rest ha
  have hz:=retract v he a
  subst x
  have hs:=seed v a
  rcases (v.box.ceiling_strength v.side).lt_or_eq with hv|hv
  · exact h f p i ⟨v,a,hs,hv,hi⟩
  exact (last_end a v.side.theta hv hs ho v.good hc).elim

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

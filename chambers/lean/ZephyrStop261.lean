import ZephyrShore261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

def Home (f:Coeff):=∃d,Stays 1 true f d ∧ d.θ<0
structure Gate (f:Coeff) (p:Params) (a:Plane):Prop extends Good p where
  up:0<a.2
  zero:p.field.eval a=0
  angle:0<p.θ
  calm:¬circuit (model p)
  top:Top p
  touch:Touch 1 true f (codeP p)
def LowFold (p:Params) (m:Plane) (x:ℝ):=∀r,0 < r → r < x → Δ p m r≤0
def Weak (f:Coeff):=∃p a,Gate f p a ∧ p.field.trace a=0
def Obstacle (f:Coeff):=∃p a x,Gate f p a ∧ p.field.trace a<0 ∧ Cross p a x ∧ deriv (Δ p a) x=0 ∧ LowFold p a x
namespace Move
variable {T t:ℝ} (h:Move p m z T)
include h
def Swept (_:Move p m z T) (t:ℝ):=∀r∈Ico 0 t,Stays 1 true (model p) (path p r)
theorem gate (ht:0<t) (hs:h.Swept t):Gate (model p) (path p t) (h.first t):=by
  let k:=sheared h.toSun ht.le
  have hc:=k.good h.toBacking.good
  have hb:k.shrink m=h.first t:=rfl
  refine ⟨hc,div_pos h.up k.width,hb ▸ k.mark h.zero,h.angle.trans_le k.angle,
    k.calm (stretch h.toSun ht) h.toBacking hc.pure,vacant h.toBacking.good ht (fun r hr=>(hs r hr).1),?_⟩
  apply attached_left ht (smooth h.toSun ht.le)
  intro r hr
  rw [Shelf.recover]
  exact hs r hr

theorem exit:Weak (model p) ∨ ∃t∈Ioo 0 T,h.Swept t ∧ ¬Hard (path p t) (h.first t):=by
  by_cases H:∃t∈Ioo 0 T,h.Swept t ∧ ¬Hard (path p t) (h.first t)
  · exact Or.inr H
  left
  refine ⟨_,_,h.gate h.endpos ?_,h.weak⟩
  intro t ht
  have hi:Stays 1 true (model p) (path p 0):=by
    rw [initial h.toSun];exact ⟨⟨_,_,h.toBacking⟩,Access.from_join (.refl h.live)⟩
  apply Duets.forever (Q:=fun r=>Stays 1 true (model p) (path p r)) hi _ _ t ⟨ht.1,le_rfl⟩
  · intro u hu hv
    rw [←Shelf.recover (path p u)] at hv
    filter_upwards [(smooth h.toSun hu.1).eventually hv.near] with v hh _
    rwa [Shelf.recover] at hh
  intro u hu hv
  have hk:=h.gate hu.1 hv
  have hg:=h.sink ⟨hu.1.le,hu.2.trans_lt ht.2⟩
  have hb:Hard (path p u) (h.first u):=by
    by_contra! hn
    exact H ⟨u,⟨hu.1,hu.2.trans_lt ht.2⟩,hv,hn⟩
  have hh:=hk.toGood.regular hk.up hk.zero hg.ne hk.calm hb hk.top.lower
  have hj:Rig 1 true (param (codeP (path p u))):=by
    have ha:=hk.toGood
    have he:=hk.zero
    rw [←Shelf.recover (path p u)] at ha he hh hg
    exact ha.known hk.up he hk.touch.rig hh hg
  simpa only [Shelf.recover] using Stays.limit hj hk.touch
end Move

end Zephyr
end Chambers.Ascend.Dune

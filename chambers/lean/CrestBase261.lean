import CrestPair261
import CrestSafety261
import AscendValeScalar261
import AscendValeAboveground261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}
variable {W:Plane→ℝ}
variable {b:ℝ→ℝ}
open Bautin (model)
variable {A B:ℝ→ℝ} {u y t:ℝ}
open Ascend (Base vertex)
open Ascend.Basin (Mark)
open Ascend.Basin.Vale (Pin wind straight steering)
variable {d:Base} {a:Patch→Plane} {i:ℝ}

def delta (p:Params) (d:Base) (z:Plane):Plane:=(-d.1*z.1+d.2.1*z.2+d.2.2,d.1*p.t)
structure Raw (p:Params) (m s:Plane) (d:Base) where
  U:Plane→ℝ
  b:ℝ→ℝ
  zero:U s=0
  smooth:∀z:Plane,0<z.2 → ContDiffAt ℝ 2 U z
  bill:∀z:Plane,0<z.2 → wedge (delta p d z) (p.field.eval z)+op (model p) U z=b z.2
  endpt:b s.2=0
  fall:deriv b s.2<0
  value:∀ y,0<y → y<s.2 → 0<b y ∨ (b y=0 ∧ y=m.2)
  fine:∀ y,0<y → ContDiffAt ℝ 2 b y

def Pulse.up (h:Pulse p m s (fun y=>y + i)):Raw p m s (Ascend.Basin.Vale.raise i) where
  U:=h.U
  b:=h.b
  zero:=h.zero
  smooth:=h.smooth
  bill z hz:=by simpa [wedge,delta,Ascend.Basin.Vale.raise] using h.bill z hz
  endpt:=h.endpt
  fall:=h.fall
  value:=h.value
  fine:=h.fine
theorem proper (h:Mark p):vertex p∈p.field.good:=by
  refine ⟨h.zero,?_⟩
  rw [h.weak];linarith only [h.positive]
theorem both (h:Mark p) (hs:Tip p s) (hi:0 ≤ i):
    Nonempty (Pulse p (vertex p) s (fun y=>y + i)):=by
  have ha:=h.toArea
  rcases ha.ne.lt_or_gt with hq|hq
  · exact Below.twin ha hq hs (proper h) ha.pos h.weak.le hi
  have hz:=Ascend.Basin.axis_zero ha hs.2.1
  obtain ⟨U,b,hU,hb,he,hf,hm,hc,hh⟩:=Ascend.Basin.Vale.pressure_scalar h hq hi hs.1 hz.2.2.1
  have ht:U s=0:=by rw [←hz.2.1] at hU;exact hU
  refine ⟨U,b,ht,fun z hy=>(hh z hy).1,?_,he,hf,?_,hc⟩
  · intro z hy
    have he:vel (model p) z=p.field.eval z:=(field_eval ..).symm
    have hd:tr (model p) z=p.field.trace z:=(field_trace ..).symm
    rw [op,he,hd,←add_sub_assoc];exact (hh z hy).2
  intro y hy hu
  rcases eq_or_ne y p.A with rfl|hr
  · exact .inr ⟨hb,rfl⟩
  exact .inl (hm y hy hu hr)
end Transfer
end Chambers.Crest
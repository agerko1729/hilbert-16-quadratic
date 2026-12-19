import AscendDuneGladeEndPoint261
import AscendDuneGladeReset261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Stream.Rill (total)
variable {i:Angle} {w:Plane} {M:ℝ}

def out (p:Params) (t:ℝ):Angle:=((p.q,p.C),t)
theorem span_large (h:Sun p) (ha:5≤p.A):5<Focused.strength p:=by
  unfold Focused.strength
  linarith only [ha,h.left,mul_pos h.left h.pos]
theorem out_path (w:Sun p) (h:p.θ<0):Pathway (out p) p.A (p.A+5):=by
  have hz t (ht:t∈Icc p.A (p.A+5)):Sun (axis (out p t)):=⟨w.pos.trans_le ht.1,w.left,w.right,w.down,w.gap⟩
  refine ⟨by linarith,fun t ht=>⟨by unfold out;fun_prop,hz _ ht,h⟩,?_⟩
  intro t ht hS
  have hv:t<5:=lt_of_not_ge fun hn=>hS.not_ge (span_large (hz _ ht) hn).le
  refine ⟨5,hv,fun u hu=>⟨u,⟨hu.1,?_⟩,rfl⟩⟩
  linarith only [hu.2,w.pos]
theorem reset_path (w:Sun p) (h:p.θ<0) (ha:5≤p.A):Pathway (reset p) (-p.q) (stopQ p):=by
  refine ⟨(start_stopQ w).1,fun t ht=>resetting w h ht,?_⟩
  intro t ht hs
  exact (hs.not_ge (span_large (resetting w h ht).2.1 ha).le).elim
theorem Pin.arrived (h:Pin f p m x):Height f:=by
  rcases (out_path h.toSun h.angle).through (show Supported f (out p p.A) from ⟨_,_,_,h,rfl⟩) with he|⟨c,m,y,hc,hg⟩
  ·exact he
  have ha:c.A=p.A+5:=congrArg Prod.snd hg
  have hv:5≤c.A:=by linarith only [ha,h.pos]
  have hs:Supported f (reset c (-c.q)):=⟨_,_,_,hc,(reset_start hc.toSun).symm⟩
  rcases (reset_path hc.toSun hc.angle hv).through hs with he|⟨_,_,_,hd,hg⟩
  ·exact he
  exact (no_reset hc.toSun hd hg).elim
theorem arrived (h:Rig 2 true p) (ht:p.θ<0):Height (model p):=by
  obtain ⟨_,_,h⟩:=h
  obtain ⟨_,_,_,hh⟩:=reaches_pin h ht (Access.from_join (.refl h.live))
  exact hh.arrived

end Glade

end Chambers.Ascend.Dune

import AscendDuneRillChordRate261
import AscendDuneRillChordSlide261
import AscendDuneRillReject261
import AscendDuneRillConnect261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

open Arch.Reel (Pole)
variable {i:Plane} {B:ℝ} {u:Base}
theorem zero_heat (h:Sun p) (hy:0<m.2) (he:p.field.eval m=0) (ht:p.field.trace m=0):p.α=0:=by
  obtain ⟨_,_,hv,_,hh⟩:=station h he
  rw [ht,Params.h] at hh
  have hd:=(div_eq_zero_iff.mp hh.symm).resolve_right hy.ne'
  have ha:m.2=p.A:=sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (by positivity))
  rw [Params.α,←ha,hv];simp
theorem cone (h:Least f c i B u) (he:p=body c u) (hb:bud f p 0) (hp:Pole p)
    (hz:Ascend.score p=0) (hs:Focused.strength p=5):False:=by
  have hg:Guard p i:=he.symm ▸ h.guard
  have hr:Rule p i B:=he.symm ▸ h.risk
  have hw:Narrow p:=he.symm ▸ h.slim.toNarrow
  have hv:H p=0:=by unfold H;rw [height_eq hp.toSun.range];exact hp.rest.level
  obtain ⟨d,hd,hH,hD⟩:=cusp hw hr hg hv hz hs
  obtain ⟨a⟩:=Arch.Reel.exists_design hp
  obtain ⟨V⟩:=hp.zeroTrace.sectionFlow
  have ha:=Chord.rate a V hz hH hD
  have hK:(crosswind p d).2.2.2=0:=hH
  have hc:=canvas (Chord.sceneP a) hp.toGood hp.rest.zero hp.angle hp.pos (x:=0) le_rfl
    (fun _=>hp.rest.weak) (Chord.jet_outer hp hz hs)
  apply strike h he hb hd ((Chord.tuck a V hK ha).pass hc (.inr hK.ge))
  filter_upwards [Chord.slide a V hz hK ha hc] with t ht
  rw [←street_eq hp.toSun] at ht
  exact ht
theorem Least.arrived (h:Least f c i B u):Arrived f:=by
  obtain ⟨m,x,hb,he,hy,ha|ha⟩:=h.hits
  · obtain ⟨rfl,ht⟩:=ha
    let p:=body c u
    have hp:Pole p:=⟨h.good,zero_heat h.good.toSun hy he ht,h.slim.turn⟩
    have hm:m=vertex p:=hp.toSun.upper_eq hp.pure hp.pos hp.rest.zero hy he
    subst m
    have hz:=Chord.flat hp hb
    have hs:=Chord.size hp hz (hb.cusp hp.toGood he hy (.inl ht))
    exact ⟨p,⟨hp.toSun,hp.angle,hp.zero,hp.away,hz,hs.lt_of_ne (cone h rfl hb hp hz)⟩,hp.toGood,hb.touch⟩
  exact (reject h rfl hb ha).elim
theorem ordered:Ordered 2 false false:=by
  apply sufficient
  intro f p m x h
  obtain ⟨_,_,_,k⟩:=h.least
  exact k.arrived

end Stream.Rill
end Chambers.Ascend.Dune

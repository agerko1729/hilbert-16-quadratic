import AscendDuneMoor261
import AscendDuneDrySink261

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
open Duets (Limits Free Stem)
variable {R : ℝ}

theorem Rest.corner (h : Rest c) (ht : c.θ≤0) : Positive.correction c 0<0 := by
  have he : Positive.correction c 0=(c.θ-c.β)*c.A := by
    unfold Positive.correction
    rw [h.pole];ring
  rw [he];exact mul_neg_of_neg_of_pos (sub_neg.mpr (ht.trans_lt h.away)) h.pos

theorem Good.desk (hs : Good c) (he : c.α=0) (ht : c.θ<0) : Gulf.Desk c (vertex c) := by
  have h := hs.rest he
  exact ⟨hs,h.toSun.well ht hs.pure h.pos h.zero,Duets.cold (h.toSun.large ht)
    h.flat.le h.away (h.corner ht.le),h.weak.le⟩

namespace Equal
open FourCycles.Saddle Bautin.Sky
theorem top (h : Sun c) (hb : 0<c.β) (hf : Pure (model c)) (hk : Mismatch c.flipped) : Top c := by
  intro G hg
  obtain ⟨z,hz,hs⟩ := Basin.encloses hg
  rcases (station h hz).1.lt_or_gt with hy|hy
  swap;exact upper_orbit hg hs hz hy
  have ht := cold h hb hf hz hy
  have ho : z∈c.field.marks := ⟨G,strong_orbit hg hz (horiz c) ht.ne hs⟩
  have he := (c.flipConjugacy h.pos.ne').mark ho
  have hv : 0<(c.flipPoint z).2 := div_pos (neg_pos.mpr hy) h.pos
  obtain ⟨l,r,hl,hu,hv,ht,hw⟩ := ((regular_nest (c.flipped_range h.range) hv).matched he).1
  exact (hk _ _ hl hu hv ht hw).elim


end Equal

theorem Touch.berth (h : Touch 1 true f v) (hs : Good (param v)) (hv : v.2.2.2=0)
    (hn : ¬circuit (model (param v))) (ht : (param v).θ≤0) : Moor v := by
  have ha := hs.sheet hv
  apply h.moor hs hv hn
  rcases ht.lt_or_eq with hh|hh
  · have hz := Gulf.dry (hs.desk ha.pole hh) ha.pole hn h
    exact hs.top (m:=vertex (param v)) ha.pos (h.size hs ha.pos hz.simple).1
  have hk : Equal.Level (param v) := ⟨hs.toSun,ha.pole,hh,hs.away⟩
  exact Equal.top hs.toSun hs.away hs.pure hk.down_miss

end Chambers.Ascend.Dune

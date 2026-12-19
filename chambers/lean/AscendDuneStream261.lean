import AscendDuneBelow261
import AscendDuneHarbor261
import AscendValeSouth261
import SctDampClean261
import SctTransfer261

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

theorem Sun.small (h:Sun c) (ht:0<c.θ) : Definite.Small c :=
  ⟨h.pos,h.left,h.k_pos,h.down,ht⟩
namespace Stream
structure Narrow (c:Params) : Prop extends Sun c where
  turn : 0<c.θ
  trace : c.α≤0
  margin : c.θ*(1+c.A)≤c.α+c.β
theorem Narrow.back (h:Narrow c) : Bautin.Sky.Mismatch c.flipped := by
  apply Basin.Vale.mismatch h.toSun.flip.pos h.left h.right
  intro y hy
  obtain ⟨ha,hb⟩:=c.flipped_residues h.pos
  unfold Positive.correction
  rw [ha,hb]
  change -c.θ*(y-1/c.A)*(1+y)+(-c.α/c.A)*(y-1/c.A)+(-c.β/c.A)*(1+y)<0
  have ht:=h.turn
  have hv:=h.pos
  apply neg_of_mul_neg_right (a:=c.A^2) _ (sq_nonneg _)
  have he:c.A^2*(-c.θ*(y-1/c.A)*(1+y)+(-c.α/c.A)*(y-1/c.A)+(-c.β/c.A)*(1+y))=
    -c.A^2*c.θ*y*(1+y)-c.A*(c.α+c.β-c.θ)*(1+y)+c.α*(1+c.A):=by field_simp;ring
  rw [he]
  have hh:0<c.α+c.β-c.θ:=by linarith only [h.margin,mul_pos ht hv]
  linarith only [show 0<c.A^2*c.θ*y*(1+y) by positivity,show 0<c.A*(c.α+c.β-c.θ)*(1+y) by positivity,
    mul_nonpos_of_nonpos_of_nonneg h.trace (add_pos zero_lt_one hv).le]
theorem narrow (h:Backing n false c m z) (hn:n≠0) (ht:0<c.θ) : Narrow c :=
  ⟨h.toSun,ht,(h.toGlass.alpha.1 h.signed).le,
    (ChamberInputs.SmallSource.margin (h.toSun.small ht) h.good.away (h.toGlass.mark hn) h.up h.signed).le⟩
theorem stable (h:Good c) (hp:0<c.θ) (he:c.field.eval m=0) (hy:0<m.2) (ht:0<c.field.trace m) :
    Sct.Stable c.field m ∧ ¬3≤(c.field.nest m).encard:=by
  by_cases hm:m∈c.field.marks
  swap
  · have hz:c.field.nest m=∅:=not_nonempty_iff_eq_empty.mp hm
    refine ⟨?_,by simp [hz]⟩
    intro _ G hG P x hP _
    exact hm ⟨G,strong_orbit hP.1 he (horiz c) ht.ne' hG⟩
  let hu:=h.toSun.small hp
  let d:=hu.node
  have hQ:1<d.v.q:=hu.direction_high.1
  have hB:0<d.v.B:=hu.direction_high.2
  obtain ⟨w,hp,hL,_,hv,ha,hh⟩:=ChamberInputs.SmallSource.below hu d hQ hB h.away hm hy ht
  constructor
  · apply Sct.Stable.oblique d
    apply Sct.Stable.both w
    have hj:w.params.field.trace (w.change.map (d.change.map m))≠0:=by
      rw [w.trace,d.trace];exact div_ne_zero ht.ne' (mul_ne_zero (neg_ne_zero.mpr hB.ne') w.hr.ne')
    exact Sct.Damp.below_clean hp hQ hL hv (w.change.equilibrium (d.change.equilibrium he)) ha hh hj
  rw [d.change.nest_count m,w.change.nest_count (d.change.map m)]
  exact DoubleParams.Below.count hp hQ hL hv ha hh
end Stream
end Chambers.Ascend.Dune

import ZephyrSlopeRidgePay261
import AscendDuneBraidLimit261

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
variable {c : Params} {z : Plane} 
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
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
structure Shore (p:Params):Prop extends Sun p where
  angle:0<p.θ
  two:2<p.A
  short:p.q<1/3
  leg:0<Confinement.c₁ p
  coefficient:p.e<0
  start:slope p (-1)<0
  back:p.θ<p.β
  top:p.α<p.A*(p.β-p.θ)
theorem Shore.away (h:Shore p):0<p.β:=h.angle.trans h.back
theorem Shore.R_one (h:Shore p):0<p.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.away
theorem shore (w:Sun p) (h:Basin.Area p) (he:p.α<p.A*(p.β-p.θ)):Shore p:=
  ⟨w,h.theta,h.large,h.high,h.c_pos,Braid.coefficient h,h.start,h.back,he⟩
theorem rules (w:Sun p) (k:Basin.Area p)
    (hx:Cross p m x) (hw:p.field.trace m<0) (hd:deriv (Δ p m) x≤0):
    Shore p∧Peak p:=by
  have hm:m∈p.field.marks:=⟨_,strong_orbit hx.periodic hx.zero (horiz p) hw.ne hx.surrounds⟩
  have hh:=(disk_marks _).subset_good hm
  have ha:0<p.α:=by
    rcases Params.sign_of_upper_mark w.range hx.pos hm with hs|hs|hs
    · exact hs.2
    · exact (hw.ne hs.1).elim
    exact (hw.not_gt hs.1).elim
  obtain ⟨G,hG,hP⟩:=hx.ray.orbit hx.zero hx.fix
  have hv:launch m x∈G∩markRay m:=hG.symm ▸ mem_singleton _
  have hz:=periodic_inside hP.periodic hh (horiz p) hv.1
  rw [delta_eq hx.ray hx.zero,sub_nonpos] at hd
  obtain ⟨h₁,h₂⟩:=ChamberInputs.smaller_residues (w.small k.theta) ha (k.theta.trans k.back).le ⟨hh,hw⟩ hx.pos hz hP hd
  refine ⟨shore w k h₂,⟨w,ha,k.theta.trans k.back,k.theta,k.high.trans (by norm_num),?_⟩⟩
  have hv:=k.room
  unfold Shelf.room Slope.dry at *
  linarith only [hv]
end Tidepool

end Zephyr
end Chambers.Ascend.Dune

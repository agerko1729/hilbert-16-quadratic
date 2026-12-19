import ZephyrShearTent261
import AscendDuneThaw261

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

theorem behind (hc:Good p):∃a,Bay p.flipped a ∧ 0<p.flipped.field.trace a ∧ Pure (model p.flipped):=by
  obtain ⟨z,hz,he⟩:=hc.rear
  have hb:Pure (model p.flipped):=Pure.pull (Bautin.Sky.exchange_push hc.range).inverse (hc.pure.scale (by simp [hc.pos.ne']))
  have hv:0<(p.flipPoint z).2:=div_pos (neg_pos.mpr hz) hc.pos
  have hr:p.flipped.field.eval (p.flipPoint z)=0:=by rw [p.flipped_field hc.pos.ne',he];simp
  have a:=hc.toSun.flip.bay hb hv hr
  have ha:p.flipped.α<0:=(p.flipped_residues hc.pos).1.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hc.away) hc.pos)
  have hh:0<p.flipped.R p.flipped.A:=neg_neg_iff_pos.mp (by
    simpa only [zero_mul] using (div_lt_iff₀ (add_pos zero_lt_one a.region.pos)).mp ha)
  refine ⟨_,a,?_,hb⟩
  rw [(station a.region hr).2.2.2.2,Params.h]
  exact div_pos (mul_pos (sub_pos.mpr ((a.sign_R a.region.pos).1.mp hh)) (add_pos zero_lt_one hv)) hv

theorem no_rear_tent {x:Plane} (hp:Backing n b p m z) (u:Tent p.flipped) (a:Bay p.flipped x) (hx:0<a.tent u):False:=by
  obtain ⟨y,k,ht,hb⟩:=behind hp.good
  have hy:=a.unique y k.upper k.zero
  subst y
  have hf:=Limit.simple_finite_fixed (fun v hv=>(hb v hv).ne') a.region.infinity
  obtain ⟨_,hr⟩:=tent_cycle a ht u hf hx
  exact hp.toGlass.no_other ⟨_,strong_orbit hr.periodic hr.zero (horiz _) ht.ne' hr.surrounds⟩ hr.pos

theorem Shear.calm (h:Shear p d s w) (hs:w<s) (hp:Backing 1 true p m z) (hd:Pure (model d)):¬circuit (model d):=by
  intro hc
  rcases h.day.emits hd hc with hu|hu <;> obtain ⟨u⟩:=hu
  · let a:=h.sun.bay hp.pure hp.up hp.zero
    exact no_tent a hp.pure hp.rises (h.tent hs u) (h.slopes a hs u)
  obtain ⟨x,a,_⟩:=behind hp.good
  have hv:=one_div_lt_one_div_of_lt h.width hs
  exact no_rear_tent hp (h.mirror.tent hv u) a (h.mirror.slopes a hv u)

end Zephyr
end Chambers.Ascend.Dune

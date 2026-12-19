import ZephyrDrift261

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

open Bautin.Sky (Mismatch)
structure Air (p:Params):Prop extends Good p where
  angle:0<p.θ
  level:p.α=0
namespace Air
variable (h:Air p)
include h
theorem height:(codeP p).2.2.2=0:= (h.toGood.rest h.level).level
theorem rear_free:Mismatch p.flipped:=by
  intro l n hl hlA hAn he hn
  let c:=p.flipped
  have w:=h.toSun.flip
  have hq:=w.left
  have hk:=w.k_pos
  have hs:0<Saddle.S c n-Saddle.S c l:=sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
  have hg:=Saddle.force_difference c w.range (by linarith only [hq]) hk hl hlA hAn he
  rw [hn,sub_self] at hg
  have hb:=(mul_eq_zero.mp hg.symm).resolve_left hs.ne'
  have hu:=Saddle.secant_bounds w.range hk hl hlA hAn
  have ht:=(one_div_pos.mpr (sub_pos.mpr hAn)).trans hu.2.2
  have ha:c.α<0:=(p.flipped_residues h.pos).1.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos h.away) h.pos)
  have hz:c.β=0:=by rw [(p.flipped_residues h.pos).2,h.level,neg_zero,zero_div]
  have hc:0<c.θ:=h.angle
  rw [hz,zero_mul] at hb
  linarith only [hb,hc,mul_neg_of_neg_of_pos ha ht]
theorem top:Top p:=Equal.top h.toSun h.away h.pure h.rear_free
theorem clear (hu:¬Nonempty (Flight p)):¬circuit (model p):=by
  intro hc
  rcases h.toSun.emits h.pure hc with he|he
  · exact hu he
  obtain ⟨u⟩:=he
  exact Wing.impossible u h.toSun.flip.range h.rear_free
theorem calm (hm:Mismatch p):¬circuit (model p):=h.clear (by rintro ⟨u⟩;exact Wing.impossible u h.range hm)
end Air

theorem sustain (h:Moor v) (hs:Safe (param v)):Sustains 1 true false v:=by
  obtain ⟨R,h,hv⟩:=h
  have hr:=h.toGood.sheet hv
  obtain ⟨a,ha,hu,hz,_⟩:=Shelf.branch h.left h.upper h.zero hr.positive
  have ht:=hr.weak
  rw [←ha] at h ht
  filter_upwards [h.near hu ht,hz,safe_near h.toSun hs] with w hh hz hs hg
  have hd:=hh hz
  have he:=hg.1
  rw [←Shelf.height_form,←height_eq hd.toSun.range] at he
  have hT:=hd.toGood.heat hd.upper hd.zero he
  exact rig hd hT (hs.high hd.toGood hg.2 hT)
theorem nurture (h:Moor v) (hw:0<(param v).θ) (hs:Safe (param v)):Nurture 1 true v:=by
  have ht:ContinuousAt (fun w:Shelf.Site=>(param w).θ) v:=(expose_reg h.choose_spec.1.left h.choose_spec.1.right).fst.snd
  filter_upwards [sustain h hs,ht.eventually_mem (Ioi_mem_nhds hw)] with w hg ht hv
  exact hg ⟨hv,ht⟩
theorem Air.continues (h:Air (param v)) (hc:¬circuit (model (param v))) (hs:Safe (param v)):
    v.2.2.2=0 ∧ (Touch 1 true f v → Nurture 1 true v):=by
  have he:= (h.toGood.rest h.level).flat
  rw [height_eq h.range,Shelf.height_form] at he
  exact ⟨he,fun ht=>nurture (ht.moor h.toGood he hc h.top) h.angle hs⟩

end Zephyr
end Chambers.Ascend.Dune

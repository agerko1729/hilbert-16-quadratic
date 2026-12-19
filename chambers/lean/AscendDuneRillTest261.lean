import AscendDuneRillDual261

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

theorem SignTest.height (h:SignTest p m):0<(codeP p).2.2.2:=by
  obtain ⟨_,_,he⟩:=h.pair
  obtain ⟨x,_,hx,_⟩:=he.repeller
  have hm:m∈p.field.marks:=⟨_,strong_orbit hx.periodic hx.zero (horiz p) h.hot.ne' hx.surrounds⟩
  have hu:p.α<0:=by
    rcases Params.sign_of_upper_mark h.toSun.range he.hy hm with hx|hx|hx
    · exact (h.hot.not_gt hx.1).elim
    · exact (h.hot.ne' hx.1).elim
    exact hx.2
  change 0<Ascend.height p (base p)
  rw [←height_eq h.toSun.range,start h.toSun]
  exact mul_pos (neg_pos.mpr hu) (add_pos zero_lt_one h.pos)
theorem SignTest.course (h:SignTest p m):Course p:=by
  obtain ⟨_,_,he⟩:=h.pair
  obtain ⟨x,_,hx,_⟩:=he.repeller
  have hm:m∈p.field.marks:=⟨_,strong_orbit hx.periodic hx.zero (horiz p) h.hot.ne' hx.surrounds⟩
  have hu:0<p.R p.A:=(height_eq h.toSun.range).trans_gt h.height
  exact ⟨h.toSun,h.angle.le,(div_neg_of_neg_of_pos (neg_neg_of_pos hu) (add_pos zero_lt_one h.pos)).le,
    ChamberInputs.SmallSource.margin (h.toSun.small h.angle) h.away hm he.hy h.hot⟩
theorem SignTest.near (h:SignTest p m):∀ᶠw in 𝓝 (codeP p),∃m,SignTest (param w) m:=by
  obtain ⟨x,y,hd⟩:=h.pair
  have hv:Good (param (codeP p)):=by simpa using h.toGood
  have ht:0<(param (codeP p)).θ:=by simpa using h.angle
  have hC:ContinuousAt (fun w:Shelf.Site=>(param w).θ) (codeP p):=by
    have hq:0<(codeP p).1.1:=h.left
    have hk:0<1-(codeP p).1.1:=h.toSun.k_pos
    unfold Params.θ Params.k Shelf.form;fun_prop (disch:=positivity)
  filter_upwards [hv.near,Arch.dip_stays hv (m:=m) (L:=x) (R:=y) (by simpa using hd),
    hC.eventually_mem (Ioi_mem_nhds ht),continuousAt_snd.snd.snd.eventually_mem (Ioi_mem_nhds h.height)]
      with w hw hW ht hr
  obtain ⟨a,ha⟩:=hW
  rw [←Shelf.height_form,←height_eq hw.range] at hr
  exact ⟨a,hw,ht,hw.heat (b:=false) ha.hy ha.he hr,_,_,ha⟩
theorem SignTest.safe (h:SignTest p m):¬circuit (model p):=by
  intro hn
  rcases h.toSun.emits h.pure hn with ha|ha
  swap;exact Wing.impossible ha.some h.toSun.flip.range h.course.back
  obtain ⟨t,ht,hu⟩:=((Sheet.sign_freq true).and_eventually ((cool_reg p).eventually h.near)).exists
  rw [Shelf.recover] at hu
  obtain ⟨m,k⟩:=hu
  obtain ⟨x,y,hd⟩:=k.pair
  have hh:Heat (cool p t) p:=⟨rfl,rfl,fun {y} _=>by dsimp [cool];change t<0 at ht;linarith only [ht]⟩
  let w:=k.toSun.bay k.pure hd.hy hd.he
  exact no_tent w k.pure k.gain.2.2 (hh.tent w.region ha.some) (hh.slopes w ha.some)
theorem SignTest.rig (h:SignTest p m):Rig 2 false p:=by
  obtain ⟨_,_,hd⟩:=h.pair
  let k:Sound p:=⟨h.course,h.toGood,h.safe⟩
  have hU:=h.toGood.regular hd.hy hd.he h.hot.ne' k.safe h.gain.1 k.top.lower
  obtain ⟨z,hz,he⟩:=h.rear
  refine ⟨m,z,⟨h.toSun,hU,h.pure,hd.hy,hd.he,hz,he,?_⟩,h.hot,h.toGood.back he hz⟩
  unfold sizes;rw [model_field,k.top.only h.toGood hd.hy hd.he,h.gain.2.1];rfl

end Stream.Rill
end Chambers.Ascend.Dune

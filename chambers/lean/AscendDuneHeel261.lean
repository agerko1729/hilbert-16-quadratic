import AscendDuneAnchor261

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

namespace Sail
open Equal (Level Sound)
open Shelf (room grade)
open Bautin.Sky.Press (V)
variable {a r s t:ℝ}
theorem Anchor.hole (h:Anchor f v) (hu:0<Balance.u (param v)) (ha:(param v).A<Balance.m₀ (param v)) : False := by
  have hx:Balance.Stable (param v) false:=⟨hu,by simpa [sign] using (sub_neg.mpr ha).le⟩
  have hc:=Sheet.fresh h.good h.flat h.tie (Balance.miss h.level hx)
  have hr:=h.good.sheet h.flat
  have hd:Hopf.first (model (param v)) (vertex (param v))<0:=by
    apply neg_of_mul_neg_right _ (pow_pos hr.freq_pos 3).le
    rw [hr.first,score,h.tie,mul_zero,add_zero]
    have hv:=(lt_div_iff₀ hr.left).mp ha
    exact mul_neg_of_pos_of_neg hr.pos (mul_neg_of_neg_of_pos (by linarith only [hv]) hr.away)
  have hn:=hc.near (Hopf.cubic hc.zero hc.trace hc.positive hd.ne)
  obtain ⟨u⟩:=h.good.tide (m:=vertex (param v)) hr.pos hr.zero h.visits.touch.rig
  have hv:=((Shelf.works hr.left).prodMk u.analytic.continuousAt).tendsto.comp u.curve
  rw [u.origin] at hv
  obtain ⟨i,hi⟩:=(hv.eventually hn).exists
  obtain ⟨z,hz⟩:=u.places i
  have he:=((hi ((evalu ..).symm.trans hz.zero)).1 (mul_pos_of_neg_of_neg
    ((trace ..).symm.trans_lt hz.signed) hd)).2
  obtain ⟨G,hG⟩:=hz.toGlass.mark (by decide)
  simp only [Function.comp_apply,model_field] at he
  have hp:=hG.1
  rw [he] at hp
  exact hp
theorem Anchor.large (h:Anchor f v) (hu:0<Balance.u (param v)) : Balance.m₀ (param v)<(param v).A := by
  by_contra! ha
  obtain ⟨t,ht,hw⟩:=((Sheet.sign_freq true).and_eventually (Sheet.changeA_reg.eventually h.near)).exists
  have hg:=hw h.flat h.tie
  exact hg.hole hu ((add_lt_of_neg_right _ ht).trans_le ha)
end Sail
end Chambers.Ascend.Dune

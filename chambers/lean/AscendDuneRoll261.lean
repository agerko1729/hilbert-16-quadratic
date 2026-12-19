import AscendDuneStones261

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

namespace Breakwater
open Equal (Level)
open Bautin.Sky (res)
variable (h:Level c) (v:Flight c) {a r s t:ℝ}
def angle (x:ℝ) := -x*(1+x)/((1-x)*(1+2*x)^2)
def height (c:Params) (x:ℝ) := B c/((1-x)*(1+2*x)^2)
def wheel (c:Params) (x:ℝ) : Shelf.Site := ((x,angle x),c.A,
  (angle x+(1+x)*(1+2*x)⁻¹^2)*(1-c.A)-height c x,0)
def steer (c:Params) (x:ℝ) := param (wheel c x)
theorem reg (hx:x∈Ioo (0:ℝ) 1) : ContinuousAt (wheel c) x:=by
  have := hx.1
  have := sub_pos.mpr hx.2
  unfold wheel angle height;fun_prop (disch:=positivity)
include h
theorem equalize (hx:x∈Ioo (0:ℝ) 1) : Level (steer c x) ∧ B (steer c x)=B c:=by
  have hq:=hx.1
  have hk:=sub_pos.mpr hx.2
  have hs:Sun (steer c x):=by
    refine ⟨h.pos,hq,hx.2,?_,?_⟩
    · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hq) (by positivity)) (by positivity)
    change 0<1+4*(1-x)*angle x
    rw [show 1+4*(1-x)*angle x=1/(1+2*x)^2 by unfold angle;field_simp;ring]
    positivity
  have ht:(steer c x).θ=0:=by dsimp [steer,wheel,Shelf.form,angle,Params.θ,Params.k];ring
  have ha:(steer c x).α=0:=by
    unfold Params.α
    rw [height_eq hs.range,steer,Shelf.height_form];simp [wheel]
  have hb:(steer c x).β=height c x:=by
    have he:=(steer c x).interpolate_e hs.pos hs.range.2.2.2
    rw [ha,sub_zero] at he
    exact sub_right_inj.mp he.symm
  have hv:=bpos h
  refine ⟨⟨hs,ha,ht,hb.trans_gt (by unfold height;positivity)⟩,?_⟩
  rw [B,hb,height]
  change (1-x)*(B c/((1-x)*(1+2*x)^2))/(1+2*x)⁻¹^2=B c
  field_simp
theorem root (hg:Good c) : wheel c c.q=codeP c:=by
  have hq:=h.left
  have hk:=h.toSun.k_pos
  change 0<1-c.q at hk
  have hu:angle c.q=c.C:=by rw [h.C];unfold angle Params.k Params.t;field_simp
  have hv:height c c.q=c.β:=by unfold height B Params.k Params.t;field_simp
  have he:=c.interpolate_e h.pos h.toSun.range.2.2.2
  rw [h.weak,sub_zero] at he
  rw [wheel,hu,hv,Shelf.code,show Ascend.height c (Ascend.base c)=0 from (hg.rest h.weak).level,he];rfl
theorem roll (hw:Wall c) (hh:c.q≤x) (ht:x<1) : Wall (steer c x):=by
  have hv:=h.left
  have hx:=hv.trans_le hh
  have hp:1≤c.A:=by linarith only [hw.1]
  obtain ⟨hl,hb⟩:=equalize h ⟨hx,ht⟩
  have hq:=bpos h
  have hk:W (steer c x)≤W c:=by
    unfold W
    rw [hb]
    change B c*(c.A^(1-x)/(1+c.A))/(1+x)≤B c*(c.A^(1-c.q)/(1+c.A))/(1+c.q)
    gcongr
  have he:Balance.m₀ (steer c x)≤Balance.m₀ c:=by
    have hz:0<1-c.q:=h.toSun.k_pos
    change (1-x)/x≤(1-c.q)/c.q;gcongr
  unfold Wall
  rw [hb]
  refine ⟨hw.1,he.trans_lt hw.2.1,le_trans ?_ hw.2.2.1,lt_of_le_of_lt ?_ hw.2.2.2.1,
    lt_of_le_of_lt ?_ hw.2.2.2.2⟩
  · gcongr
  · have :=wpos hl;gcongr
  change c.A/x≤c.A/c.q
  gcongr
end Breakwater
end Chambers.Ascend.Dune

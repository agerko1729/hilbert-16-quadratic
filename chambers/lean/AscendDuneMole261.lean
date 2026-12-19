import AscendDuneBreakwater261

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
open FourCycles.Saddle (S J Jd J_deriv)
def W (c:Params) := B c*J c c.A/(1+c.q)
def Wall (c:Params) := 16<c.A ∧ Balance.m₀ c<c.A ∧ 16*W c≤B c ∧ 4*(W c)^2<c.A*B c ∧ c.A/c.q<B c
def G (c:Params) (y:ℝ) := W c/S c y
def L (c:Params) (y:ℝ) := -(c.k*G c y)/y
include h
theorem wpos : 0<W c := by
  have hq:=h.left;have ha:=h.pos;have := bpos h
  have :=FourCycles.Saddle.S_pos c ha
  unfold W J;positivity
theorem small (hw:Wall c) : J c c.A<1/2 := by
  have hh:=hw.2.2.1
  have hq:=add_pos zero_lt_one h.left
  unfold W at hh
  rw [←mul_div_assoc,div_le_iff₀ hq] at hh
  have hu:16*J c c.A≤1+c.q:=by
    apply (mul_le_mul_iff_left₀ (bpos h)).mp
    linarith only [hh]
  linarith only [hu,h.right]
theorem rise (hx:0<x) (hy:x≤y) (hr:y≤Balance.m₀ c) : J c x≤J c y := by
  have hd {z} (hz:z∈Icc x y) := J_deriv c (hx.trans_le hz.1)
  have hm:MonotoneOn (J c) (Icc x y):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun z hz=>(hd hz).continuousAt.continuousWithinAt)
      (fun z hz=>(hd (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have ht:=interior_subset hz
    rw [(hd ht).deriv]
    have hq:0≤c.k-c.q*z:=by have :=(le_div_iff₀ h.left).mp (ht.2.trans hr);linarith only [this]
    have hv:=hx.trans_le ht.1
    have :=FourCycles.Saddle.S_pos c hv
    unfold Jd;positivity
  exact hm (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
theorem fall (hx:Balance.m₀ c≤x) (hy:x≤y) : J c y≤J c x := by
  have hp:0<x:=(Balance.valid h.toSun).trans_le hx
  have hd {z} (hz:z∈Icc x y) := J_deriv c (hp.trans_le hz.1)
  have hm:AntitoneOn (J c) (Icc x y):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun z hz=>(hd hz).continuousAt.continuousWithinAt)
      (fun z hz=>(hd (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have ht:=interior_subset hz
    rw [(hd ht).deriv]
    have hq:c.k-c.q*z≤0:=by have :=(div_le_iff₀ h.left).mp (hx.trans ht.1);linarith only [this]
    have hv:=hp.trans_le ht.1
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (FourCycles.Saddle.S_pos c hv).le hq)
      (by positivity)
  exact hm (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
theorem sign (hw:Wall c) (hy:1≤y) : 0≤(y-c.A)*(J c c.A-J c y) := by
  rcases le_total c.A y with hh|hh
  · exact mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (fall h hw.2.1.le hh))
  apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh)
  apply sub_nonpos.mpr
  rcases le_total (Balance.m₀ c) y with ht|ht
  · exact fall h ht hh
  exact le_trans (by simpa [J,S,one_add_one_eq_two] using (small h hw).le) (rise h zero_lt_one hy ht)
end Breakwater
end Chambers.Ascend.Dune

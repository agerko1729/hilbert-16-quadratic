import AscendDuneCarry261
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
include h
theorem transfer {W K:ℝ→ℝ} (hx:0<x) (hy:x≤y) (ht:W x<H v x)
    (hK:∀t∈Icc x y,ContinuousAt K t) (hd:∀t∈Icc x y,HasDerivAt W (K t) t)
    (hu:∀t∈Icc x y, K t*(t*R c (W t) t)≤E c (W t) t) : W y<H v y:=by
  let g:=fun z=>(z^2*(1-H v z-W z)+2*(1-c.A)*z-c.A*j c-K z*z^3/c.k)/D v z
  have hf {z} (hz:z∈Icc x y):=(speed h v (hx.trans_le hz.1)).fun_sub (hd _ hz)
  have hr:ContinuousOn g (Icc x y) := by
    intro r hr
    apply ContinuousAt.continuousWithinAt
    have ha:ContinuousAt (H v) r:=(speed h v (hx.trans_le hr.1)).continuousAt
    have he:ContinuousAt W r:=(hd _ hr).continuousAt
    have hq:=hK r hr
    have hh:ContinuousAt (D v) r:=by unfold D R;fun_prop
    have ho: D v r≠0 := (pos h v (hx.trans_le hr.1)).ne'
    unfold g;fun_prop (disch:=assumption)
  apply sub_pos.mp (carry (f:=fun z=>H v z-W z) hy (fun z hz=>(hf hz).differentiableAt) hr (sub_pos.mpr ht) ?_)
  intro z hz
  rw [(hf hz).deriv,le_sub_iff_add_le,le_div_iff₀ (pos h v (hx.trans_le hz.1))]
  have hh:=hu z hz
  have ht:D v z≠0:=(pos h v (hx.trans_le hz.1)).ne'
  have ho:g z*D v z=z^2*(1-H v z-W z)+2*(1-c.A)*z-c.A*j c-K z*z^3/c.k:=div_mul_cancel₀ _ ht
  rw [add_mul,mul_right_comm,ho]
  unfold D R E at *
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]
end Breakwater
end Chambers.Ascend.Dune

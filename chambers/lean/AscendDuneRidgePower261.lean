import AscendDuneRidge261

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

namespace Stream.Lowland
variable {t s l:ℝ}

theorem residual {g:ℝ→ℝ} {b:ℝ} (h:HasDerivAt g b x) (he:g x=0):
    Tendsto (fun t=>g t/(t-x)) (𝓝[>] x) (𝓝 b):=by
  have hr:𝓝[>] x≤𝓝[≠] x:=nhdsWithin_mono _ (fun _ ht=>ne_of_gt ht)
  apply (h.tendsto_slope.mono_left hr).congr'
  exact Eventually.of_forall fun t=>by rw [_root_.slope_def_field,he,sub_zero]
theorem ridge_power {C e j:ℝ→ℝ} {a b d:ℝ} (hC:HasDerivAt C a x) (he:HasDerivAt e b x)
    (hj:HasDerivAt j d x) (hc:C x=0) (hf:e x=0) (hh:j x=0) (ha:0<a) (hg:b^2<4*a*d):
    ∀ᶠ t in 𝓝[>] x, ∀y:ℝ, 0<C t*y^2+e t*y+j t:=by
  have hr:=residual hC hc
  have hw:= ((hr.const_mul 4).mul (residual hj hh)).sub ((residual he hf).pow 2)
  filter_upwards [eventually_mem_nhdsWithin,hr.eventually (Ioi_mem_nhds ha),
    hw.eventually (Ioi_mem_nhds (sub_pos.mpr hg))] with t ht hp hv y
  have hpos:=sub_pos.mpr (show x<t from ht)
  have hh:0<C t:=(div_pos_iff_of_pos_right hpos).mp hp
  change 0<4*(C t/(t-x))*(j t/(t-x))-(e t/(t-x))^2 at hv
  field_simp at hv
  apply pos_of_mul_pos_right (a:=4*C t) _ (by positivity)
  linarith only [hv,sq_nonneg (2*C t*y+e t)]
local notation "V" => Bautin.Sky.Press.V
variable {g:ℝ→Params}
def move (g:ℝ→Params) (x t:ℝ):=((g t).A-(g x).A)/(V (g x)).1
structure Correct (g:ℝ→Params) (x:ℝ) where
  α:ℝ
  gamma:ℝ
  mu:ℝ
  nu:ℝ
  rateA:HasDerivAt (fun t=>(g t).A) (α*(V (g x)).1) x
  rateC:HasDerivAt (fun t=>(g t).C) gamma x
  rateE:HasDerivAt (fun t=>(g t).e) (α*(V (g x)).2.1+mu) x
  rateJ:HasDerivAt (fun t=>(g t).j) (α*(V (g x)).2.2+nu) x
  positive:0<gamma
  vertex:mu^2<4*gamma*nu
  live:(V (g x)).1≠0
theorem Correct.moveD (h:Correct g x):HasDerivAt (move g x) h.α x:=by
  apply ((h.rateA.sub_const _).div_const _).congr_deriv
  exact mul_div_cancel_right₀ _ h.live
theorem Correct.power (h:Correct g x) (M:ℝ) :∀ᶠ t in 𝓝[>] x, ∀y:ℝ, (move g x t)^2*M<
    ((g t).C-(g x).C)*y^2+((g t).e-(g x).e-move g x t*(V (g x)).2.1)*y+(g t).j-(g x).j-move g x t*(V (g x)).2.2:=by
  have h₀:move g x x=0:=by simp [move]
  have he:HasDerivAt (fun t=>(g t).e-(g x).e-move g x t*(V (g x)).2.1) h.mu x:=by
    apply ((h.rateE.sub_const _).fun_sub (h.moveD.mul_const _)).congr_deriv;ring
  have hj:HasDerivAt (fun t=>(g t).j-(g x).j-move g x t*(V (g x)).2.2-(move g x t)^2*M) h.nu x:=by
    apply (((h.rateJ.sub_const _).fun_sub (h.moveD.mul_const _)).fun_sub ((h.moveD.pow 2).mul_const _)).congr_deriv
    simp [h₀]
  filter_upwards [ridge_power (h.rateC.sub_const (g x).C) he hj (sub_self _) (by simp [h₀]) (by simp [h₀]) h.positive h.vertex] with t ht y
  linarith only [ht y]
end Stream.Lowland

end Chambers.Ascend.Dune

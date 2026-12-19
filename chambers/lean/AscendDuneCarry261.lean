import AscendDuneCruise261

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
theorem carry {f g:ℝ→ℝ} (hxy:x≤y)
    (hd:∀z∈Icc x y,DifferentiableAt ℝ f z)
    (hg:ContinuousOn g (Icc x y)) (hf:0<f x)
    (hb:∀z∈Icc x y,g z*f z≤deriv f z) : 0<f y:=by
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hg).bddBelow
  have he {z} (hz:z∈Icc x y):K≤g z:=hK (mem_image_of_mem g hz)
  let F:=fun x=>Real.exp (-K*x)*f x
  have hD {z} (hz:z∈Icc x y) : HasDerivAt F (Real.exp (-K*z)*(deriv f z-K*f z)) z:=by
    apply ((((hasDerivAt_id' z).const_mul (-K)).exp).fun_mul (hd z hz).hasDerivAt).congr_deriv
    ring
  apply Duets.forever (Q:=fun t=>0<f t) hf _ _ y ⟨hxy,le_rfl⟩
  · intro t ht hh
    exact ((hd t ht).continuousAt.eventually_mem (Ioi_mem_nhds hh)).mono fun _ hv _=>hv
  intro t ht hh
  have hk {z} (hz:z∈Icc x t):z∈Icc x y:=⟨hz.1,hz.2.trans ht.2⟩
  have hm:MonotoneOn F (Icc x t):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ hz=>(hD (hk hz)).continuousAt.continuousWithinAt)
      (fun _ hz=>(hD (hk (interior_subset hz))).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [interior_Icc] at hz
    have hv:=hk (Ioo_subset_Icc_self hz)
    rw [(hD hv).deriv]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_right (he hv) (hh z (Ioo_subset_Ico_self hz)).le).trans (hb z hv)))
  have hv:=hm (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1.le
  exact pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) hf).trans_le hv) (Real.exp_pos _).le
end Breakwater
end Chambers.Ascend.Dune

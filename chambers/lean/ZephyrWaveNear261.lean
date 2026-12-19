import ZephyrWaveShore261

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
theorem Shore.heat (h:Shore p) (ht:0≤t):Shore (cool p t):=by
  have hs:Sun (cool p t):=⟨h.pos,h.left,h.right,h.down,h.gap⟩
  have hv:0≤t/(1+p.A):=div_nonneg ht (add_pos zero_lt_one h.pos).le
  have hb:p.β≤(cool p t).β:=by rw [beta_up];exact le_add_of_nonneg_right hv
  refine ⟨hs,h.angle,h.two,h.short,h.leg,h.coefficient,h.start,h.back.trans_le hb,?_⟩
  rw [alpha_up]
  exact ((sub_le_self _ hv).trans_lt h.top).trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hb _) h.pos.le)
theorem Shore.near (h:Shore (Stream.Rill.body p u)):∀ᶠw in 𝓝 u,Shore (Stream.Rill.body p w):=by
  have hu:0<u.1:=h.pos
  have hq:0<p.q:=h.left
  have hv:∀ᶠw:Base in 𝓝 u,2<w.1:=continuousAt_fst.eventually_mem (Ioi_mem_nhds h.two)
  have hC:Continuous (fun w:Base=>Confinement.c₁ (Stream.Rill.body p w)):=by
    simp only [Confinement.c₁,Stream.Rill.body,Stream.Rill.frame,Shelf.form,Params.t];fun_prop
  have hE:Continuous (fun w:Base=>(Stream.Rill.body p w).e):=by unfold Stream.Rill.body Stream.Rill.frame Shelf.form;fun_prop
  have hS:Continuous (fun w:Base=>slope (Stream.Rill.body p w) (-1)):=by
    simp only [Confinement.slope,Confinement.c₁,Confinement.c₂,Stream.Rill.body,Stream.Rill.frame,Shelf.form,Params.t];fun_prop
  have hB:ContinuousAt (fun w:Base=>(Stream.Rill.body p w).β) u:=by
    simp only [Params.β,Params.R,Params.xNull_eq,Stream.Rill.body,Stream.Rill.frame,Shelf.form,Params.t];fun_prop (disch:=positivity)
  have hA:ContinuousAt (fun w:Base=>(Stream.Rill.body p w).α) u:=by
    simp only [Params.α,Params.R,Params.xNull_eq,Stream.Rill.body,Stream.Rill.frame,Shelf.form,Params.t];fun_prop (disch:=positivity)
  have hs:∀ᶠw in 𝓝 u,(Stream.Rill.body p w).α<w.1*((Stream.Rill.body p w).β-p.θ):=
    hA.eventually_lt (continuousAt_fst.mul (hB.sub continuousAt_const)) h.top
  filter_upwards [hv,hC.continuousAt.eventually_mem (Ioi_mem_nhds h.leg),hE.continuousAt.eventually_mem (Iio_mem_nhds h.coefficient),
    hS.continuousAt.eventually_mem (Iio_mem_nhds h.start),hB.eventually_mem (Ioi_mem_nhds h.back),hs] with w hw h₁ h₂ h₃ h₄ h₅
  exact ⟨⟨(by change 0<w.1;linarith only [hw]),h.left,h.right,h.down,h.gap⟩,h.angle,hw,h.short,h₁,h₂,h₃,h₄,h₅⟩
end Tidepool

end Zephyr
end Chambers.Ascend.Dune

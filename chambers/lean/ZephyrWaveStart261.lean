import ZephyrWaveTrigger261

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
open Dune.Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}

theorem Shore.open_site (h:Shore (param v)):∀ᶠw in 𝓝 v,Shore (param w):=by
  have ha:0<v.2.1:=h.pos
  have hq:0<v.1.1:=h.left
  have hk:0<1-v.1.1:=h.toSun.k_pos
  have hT:ContinuousAt (fun w:Shelf.Site=>(param w).θ) v:=by
    simp only [Params.θ,Params.k,Shelf.form];fun_prop (disch:=positivity)
  have hC:ContinuousAt (fun w:Shelf.Site=>Confinement.c₁ (param w)) v:=by
    simp only [Confinement.c₁,Shelf.form,Params.t];fun_prop (disch:=positivity)
  have hS:ContinuousAt (fun w:Shelf.Site=>slope (param w) (-1)) v:=by
    simp only [Confinement.slope,Confinement.c₁,Confinement.c₂,Shelf.form,Params.t]
    fun_prop (disch:=positivity)
  have hB:ContinuousAt (fun w:Shelf.Site=>(param w).β) v:=by
    simp only [Params.β,Params.R,Params.xNull_eq,Shelf.form,Params.t];fun_prop (disch:=positivity)
  have hA:ContinuousAt (fun w:Shelf.Site=>(param w).α) v:=by
    simp only [Params.α,Params.R,Params.xNull_eq,Shelf.form,Params.t];fun_prop (disch:=positivity)
  have hd:ContinuousAt (fun w:Shelf.Site=>(param w).A) v:=continuousAt_snd.fst
  have hh:ContinuousAt (fun w:Shelf.Site=>(param w).q) v:=continuousAt_fst.fst
  have he:ContinuousAt (fun w:Shelf.Site=>(param w).e) v:=continuousAt_snd.snd.fst
  filter_upwards [h.toSun.near,hT.eventually_mem (Ioi_mem_nhds h.angle),hd.eventually_mem (Ioi_mem_nhds h.two),
    hh.eventually_mem (Iio_mem_nhds h.short),hC.eventually_mem (Ioi_mem_nhds h.leg),
    he.eventually_mem (Iio_mem_nhds h.coefficient),hS.eventually_mem (Iio_mem_nhds h.start),
    hT.eventually_lt hB h.back,hA.eventually_lt (hd.mul (hB.sub hT)) h.top] with w h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

theorem start_obstacle (h:Obstacle f) (hh:¬Home f):∃p m x,Stone f p m x:=by
  obtain ⟨p,m,x,k,ht,hx,hd,_⟩:=h
  have ha:=Braid.region k.toSun k.angle k.away.le hx ht hd.le
  have hs:Shore (param (codeP p)):=by simpa using (rules k.toSun ha hx ht hd.le).1
  obtain ⟨u,hU,hS⟩:=(k.touch.and_eventually hs.open_site).exists
  obtain ⟨_,_,_,_,hV⟩:=trigger hS hU hh
  exact ⟨_,_,_,hV⟩
end Tidepool
end Zephyr
end Chambers.Ascend.Dune

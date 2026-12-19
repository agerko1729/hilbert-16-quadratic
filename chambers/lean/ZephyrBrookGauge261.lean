import ZephyrBrookRise261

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
variable {p d:Params} {s w:ℝ}

namespace Brook
open Stream.Rill
variable {t:ℝ}
namespace High
variable (h:High p)
include h
theorem scoreD (ht:p.A≤t):
    HasDerivAt (score p) (p.q*b p t+(p.q*t-p.k)*rateB p t+2*p.k*(1+t)*p.θ) t:=by
  let v:=hasDerivAt_id' t
  apply (((((v.const_mul p.q).sub_const p.k).fun_mul (h.derivative ht)).fun_add
     ((((v.const_add 1).fun_pow 2).const_mul p.k).mul_const p.θ))).congr_deriv
  ring
theorem outward (ht:p.A<t) (hz:score p t=0):0<deriv (score p) t:=by
  have hk:=h.larger ht.le
  have hu:=add_pos zero_lt_one (h.pos.trans ht)
  have hd:5<(1+2*p.q)*(1+t):=h.height.trans_lt (mul_lt_mul_of_pos_left (add_lt_add_right ht 1) (by linarith only [h.left]))
  rw [(h.scoreD ht.le).deriv]
  have he:(p.q*b p t+(p.q*t-p.k)*rateB p t+2*p.k*(1+t)*p.θ)*((1+t)*X p t)=
    ((1+2*p.q)*(1+t)-5)*b p t:=by
    unfold rateB;field_simp
    unfold score at hz
    unfold X Params.k at *
    linear_combination 2*((1-p.q)*t-1-p.q)*hz
  exact pos_of_mul_pos_left (he.trans_gt (mul_pos (sub_pos.mpr hd) (h.posB ht.le))) (mul_pos hu hk).le
theorem high (ht:p.A≤t):High (run p t):=by
  obtain ⟨hv,he⟩:=h.places ht
  refine ⟨h.deep ht,hv,he.trans_gt (h.posB ht),(h.score_eq ht).trans_gt ?_⟩
  have hz:0<score p p.A:=by rw [score,h.zero];exact h.bright
  apply Duets.forever (Q:=fun u=>0<score p u) hz _ _ t ⟨ht,le_rfl⟩
  · intro u hu hs
    exact ((h.scoreD hu.1).continuousAt.eventually_mem (Ioi_mem_nhds hs)).mono fun _ he _=>he
  intro u hu hj
  have hl:∀ᶠv in 𝓝[<] u,0≤score p v:=(show ∀ᶠv in 𝓝[<] u,v∈Ioo p.A u from Ioo_mem_nhdsLT hu.1).mono
    fun _ hv=>(hj _ (Ioo_subset_Ico_self hv)).le
  have he:=h.scoreD hu.1.le
  refine (ge_of_tendsto (he.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hl).lt_of_ne' ?_
  intro hz
  have hj:=Glen.left_deriv he (hz.symm ▸ hl)
  exact (h.outward hu.1 hz).not_ge (he.deriv.trans_le hj)
end High

end Brook

end Zephyr
end Chambers.Ascend.Dune

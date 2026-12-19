import ZephyrBrookEnd261
import AscendDuneLinenSeed261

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

namespace Bluff
open Stream.Rill Brook
open Arch.Arc.Loom (Scene)
variable {t R:ℝ} {a:Scene p (vertex p)}
open Joint
theorem seed (h:Rest (param v)) (hs:0<Ascend.score (param v))
    {a:Shelf.Site→Plane} (ha:AnalyticAt ℝ a v) (he:a v=vertex (param v)) (k:Air (param v)) (hd:Dock (param v) (a v) R):
    ∃L∈Ioo 0 R,∀ᶠw in 𝓝 v,0<Δ (param w) (a w) L ∧
    ((param w).field.trace (a w)<0→∀x,Cross (param w) (a w) x→deriv (Δ (param w) (a w)) x=0→L<x):=by
  let p:=param v
  have hz:vel (model p) (a v)=0:=by rw [he,←evalu,h.zero]
  have ht:tr (model p) (a v)=0:=by rw [he,←trace,h.weak]
  have hv:0<det (model p) (a v):=by rw [he,←determinant];exact h.positive
  have h₁:0<Chambers.Hopf.first (model p) (a v):=by rw [he];exact pos_first h hs
  obtain ⟨U,hR,hc⟩:=Chambers.Hopf.cubic hz ht hv h₁.ne'
  obtain ⟨δ,hδ,hH⟩:=shrinks (Chambers.Hopf.zeroTrace ht hv) hR
  have hN:∀ᶠu:Shelf.Site×ℝ in 𝓝 (v,0),dist (launch (a u.1) u.2) (a v)<δ:=by
    have hK:ContinuousAt (fun u:Shelf.Site×ℝ=>a u.1) (v,0):=
      ha.continuousAt.comp (x:=(v,0)) (f:=Prod.fst) continuousAt_fst
    have hh:ContinuousAt (fun u:Shelf.Site×ℝ=>launch (a u.1) u.2) (v,0):=by unfold launch;fun_prop
    exact hh.eventually_mem (show Metric.ball (a v) δ∈𝓝 (launch (a v) 0) by
      rw [show launch (a v) 0=a v by simp [launch]];exact Metric.ball_mem_nhds _ hδ)
  obtain ⟨d,hD,hN⟩:=prod_radius hN
  obtain ⟨L,hL,hU⟩:=Brook.inner k hs (lt_min hD hd.length)
  have hLt:=lt_of_lt_of_le hL.2 (min_le_right _ _)
  have hS:=hd.stem L ⟨hL.1,hLt.le⟩
  rw [←he] at hU
  refine ⟨L,⟨hL.1,hLt⟩,?_⟩
  let F:=fun w=>(model (param w),a w)
  have hl:Tendsto F (𝓝 v) (𝓝 (model p,a v)):=((Shelf.works h.left).prodMk ha.continuousAt).tendsto
  filter_upwards [hl.eventually (hc 1 zero_lt_one),((Chambers.Hopf.params.tendsto _).comp hl).eventually hH,
    (Shelf.fixed_ray h.left ha hS ((evalu ..).trans hz)).eventually_mem (Ioi_mem_nhds hU),hN] with w hc hh hT hK
  refine ⟨hT,?_⟩
  intro hot x hx hne
  rcases lt_or_ge L x with hy|hy
  · exact hy
  have hb:range hx.L.z∈Chambers.Hopf.small (model (param w)) (a w) U:=by
    simp only [Function.comp_apply,F,model_field,Flow.field_coefficients] at hh
    rw [Chambers.Hopf.small,model_field]
    exact ⟨hx.periodic,hh (horiz _) hx.zero _ hx.periodic hx.surrounds
      ⟨_,hx.launch_mem,hK x (by rw [abs_of_pos hx.ray.pos];exact (hy.trans_lt hL.2).trans_le (min_le_left _ _))⟩⟩
  have h₀:vel (model (param w)) (a w)=0:=(evalu ..).symm.trans hx.zero
  obtain ⟨G,hG,_,hg⟩:=(hc h₀).2 (mul_neg_of_neg_of_pos ((trace ..).symm.trans_lt hot) h₁)
  dsimp only [F] at hG hg
  rw [hg,mem_singleton_iff] at hb
  rw [←hb,model_field] at hG
  exact (Arch.Linen.slope_ne hx hG.2 hne).elim

end Bluff

end Zephyr
end Chambers.Ascend.Dune

import AscendDuneLinenSlope261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Linen
open FourCycles Confinement Restoration One.Stable
open Joint
open Motion (col)
open Load (Thread)
variable {L R : ℝ}

theorem slope_ne (hx:Cross p m x) (hh:p.field.hyperbolic (range hx.L.z)):deriv (Δ p m) x≠0:=by
  obtain ⟨Q,r,hQ,he⟩:=hh
  rw [Duets.D,delta_eq hx.ray hx.zero,sub_ne_zero]
  obtain ⟨G,hG,hP⟩:=hx.ray.orbit hx.zero hx.fix
  have hv:launch m x∈G∩markRay m:=hG.symm ▸ mem_singleton _
  rw [hP.periodic.eq_of_mem hx.periodic hv.1 hx.launch_mem] at hP
  exact (hP.deriv_eq hQ).trans_ne he

def Shield (c:Params) (m:Plane):=
  0<c.field.trace m→∀x,Cross c m x→deriv (Δ c m) x=0→∃L∈Ioo 0 x,Δ c m L<0
theorem seed (h:Rest (param v)) (hs:Ascend.score (param v)<0)
    {a:Shelf.Site→Plane} (ha:AnalyticAt ℝ a v) (he:a v=vertex (param v)):
    ∀ᶠw in 𝓝 v,Shield (param w) (a w):=by
  let p:=param v
  have hz:vel (model p) (a v)=0:=by rw [he,←evalu,h.zero]
  have ht:tr (model p) (a v)=0:=by rw [he,←trace,h.weak]
  have hv:0<det (model p) (a v):=by rw [he,←determinant];exact h.positive
  have h₁:Chambers.Hopf.first (model p) (a v)<0:=by rw [he];exact neg_first h hs
  obtain ⟨R,hR,hc⟩:=Chambers.Hopf.cubic hz ht hv h₁.ne
  obtain ⟨δ,hδ,hH⟩:=shrinks (Chambers.Hopf.zeroTrace ht hv) hR
  have hN:∀ᶠu:Shelf.Site×ℝ in 𝓝 (v,0),dist (launch (a u.1) u.2) (a v)<δ:=by
    have hK:ContinuousAt (fun u:Shelf.Site×ℝ=>a u.1) (v,0):=
      ha.continuousAt.comp (x:=(v,0)) (f:=Prod.fst) continuousAt_fst
    have hh:ContinuousAt (fun u:Shelf.Site×ℝ=>launch (a u.1) u.2) (v,0):=by unfold launch;fun_prop
    exact hh.eventually_mem (show Metric.ball (a v) δ∈𝓝 (launch (a v) 0) by
      rw [show launch (a v) 0=a v by simp [launch]];exact Metric.ball_mem_nhds _ hδ)
  obtain ⟨d,hd,hN⟩:=prod_radius hN
  obtain ⟨L,hL,hS,hU⟩:=inner_dip h hs hd
  rw [←he] at hS hU
  let F:=fun w=>(model (param w),a w)
  have hl:Tendsto F (𝓝 v) (𝓝 (model p,a v)):=((Shelf.works h.left).prodMk ha.continuousAt).tendsto
  filter_upwards [hl.eventually (hc 1 zero_lt_one),((Chambers.Hopf.params.tendsto _).comp hl).eventually hH,
    (Shelf.fixed_ray h.left ha hS ((evalu ..).trans hz)).eventually_mem (Iio_mem_nhds hU),hN] with w hc hh hT hK hot x hx hne
  rcases lt_or_ge L x with hy|hy
  · exact ⟨L,⟨hL.1,hy⟩,hT⟩
  have hb:range hx.L.z∈Chambers.Hopf.small (model (param w)) (a w) R:=by
    simp only [Function.comp_apply,F,model_field,Flow.field_coefficients] at hh
    rw [Chambers.Hopf.small,model_field]
    exact ⟨hx.periodic,hh (horiz _) hx.zero _ hx.periodic hx.surrounds
      ⟨_,hx.launch_mem,hK x (by rw [abs_of_pos hx.ray.pos];exact hy.trans_lt hL.2)⟩⟩
  have h₀:vel (model (param w)) (a w)=0:=(evalu ..).symm.trans hx.zero
  obtain ⟨G,hG,_,hg⟩:=(hc h₀).2 (mul_neg_of_pos_of_neg ((trace ..).symm.trans_gt hot) h₁)
  dsimp only [F] at hG hg
  rw [hg,mem_singleton_iff] at hb
  rw [←hb,model_field] at hG
  exact (slope_ne hx hG.2 hne).elim
end Linen
end Arch

end Chambers.Ascend.Dune

import ZephyrGlenLift261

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

namespace Glen
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
theorem track (h:Sun p) (hn:p.A≠stop p) (ht:0≤t):
    Course.Track (run p) (velP (run p t)) (1+a p t) t:=by
  let v:=run p t
  have hs:=sub h ht
  have hp:0<1+a p t:=add_pos zero_lt_one hs.pos
  let d:=dir v
  have h₁:HasDerivAt (a p) ((1+a p t)*d.1) t:=by
    apply (aD h t).congr_deriv
    change 2-p.k*(1+a p t)=(1+a p t)*(2/(1+a p t)-p.k)
    field_simp
  have h₂:HasDerivAt (b p) ((1+a p t)*d.2.1) t:=by
    apply (bD h t).congr_deriv
    change -p.k*(1+a p t)*p.θ-b p t=(1+a p t)*(-p.k*p.θ-(run p t).β/(1+a p t))
    rw [(places h ht).2];field_simp
  have ne:d.1≠0:=by
    intro he
    have hu:2-p.k*(1+a p t)=0:=by rw [(aD h t).unique h₁,he,mul_zero]
    have hz:a p t=stop p:=by
      apply mul_left_cancel₀ h.k_pos.ne'
      linarith only [hu,scale h]
    have hx:=mul_ne_zero (sub_ne_zero.mpr hn) (Real.exp_ne_zero (-p.k*t))
    unfold a at hz
    exact hx (by linarith only [hz])
  let E:=fun x=>(run p x).e
  have h₃:HasDerivAt E ((1+a p t)*ed v d) t:=by
    apply (((h₁.const_sub 1).const_mul (p.C+(1+p.q)*p.t^2)).fun_sub h₂).congr_deriv
    change _=(1+a p t)*(-(p.C+(1+p.q)*p.t^2)*d.1-d.2.1)
    ring
  refine ⟨fun _=>rfl,fun _=>rfl,ne,hp,h₁,h₃,?_⟩
  have hh:=((h₁.fun_mul ((h₁.const_mul p.C).fun_add h₃)).const_sub ((1+p.q)*p.t^2)).add_const 0
  apply hh.congr_deriv
  change _=(1+a p t)*(0-(2*p.C*a p t+E t)*d.1-a p t*ed v d)
  ring

end Glen

end Zephyr
end Chambers.Ascend.Dune

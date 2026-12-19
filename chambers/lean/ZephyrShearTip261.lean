import ZephyrShearMark261
import RawTurn261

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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

open FourCycles.Perko
namespace Shear
variable (h:Shear p d s w)
include h
def frame : Plane ≃ₜ Plane where
  toFun:=h.widen
  invFun:=h.shrink
  right_inv:=h.undo
  left_inv:=by intro a;ext <;> dsimp [widen,shrink] <;> field_simp [h.width.ne',h.pos.ne']
  continuous_toFun:=by unfold widen;fun_prop
  continuous_invFun:=by unfold shrink;fun_prop
def change:Conjugacy d.field ((Saddle.chart p).tipped (s/w-1)).field where
  map:=h.frame
  scale:=s
  nz:=h.pos.ne'
  df:=by change Differentiable ℝ h.widen;unfold widen;fun_prop
  db:=by change Differentiable ℝ h.shrink;unfold shrink;fun_prop
  velocity:=by
    intro a
    change _=s • fderiv ℝ h.widen a (d.field.eval a)
    have hd:=((hasFDerivAt_fst (𝕜:=ℝ) (p:=a)).const_mul s).prodMk ((hasFDerivAt_snd (𝕜:=ℝ) (p:=a)).const_mul w)
    change HasFDerivAt h.widen _ a at hd
    rw [hd.fderiv,Chart.tipped_eval,Saddle.chart_field,evalu,evalu]
    apply Prod.ext
    · change _=s*(s*(vel (model d) a).1)
      change (vel (model p) (h.widen a)).1+(s/w-1)*(vel (model p) (h.widen a)).2=_
      linarith only [h.eval_fst a]
    change (vel (model p) (h.widen a)).2=s*(w*(vel (model d) a).2)
    rw [←h.eval_snd,mul_assoc]
theorem launch_frame (a:Plane) (t:ℝ):h.change.map (launch a t)=launch (h.widen a) (s*t):=by
  change h.widen (launch a t)=_
  ext <;> dsimp [widen,launch] <;> ring
theorem ray_image (a:Plane):h.change.map '' markRay a=markRay (h.widen a):=by
  ext b
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨s*x,mul_pos h.pos hx,(h.launch_frame _ _).symm⟩
  rintro ⟨y,hy,rfl⟩
  refine ⟨launch a (y/s),⟨_,div_pos hy h.pos,rfl⟩,?_⟩
  rw [h.launch_frame,mul_div_cancel₀ _ h.pos.ne']
theorem tipped (hr:HasRay d.field m x):
    (Saddle.chart p).tippedGap (h.widen m) (s/w-1,s*x)=s*Δ d m x:=by
  have hh:=h.change.firstHit h.pos hr.hit
  rw [h.ray_image,h.launch_frame,h.launch_frame] at hh
  change rayReturn _ _ _-_=s*(rayReturn _ _ x-x)
  rw [rayReturn_eq (mul_pos h.pos hr.pos') hh]
  ring
theorem derivative (hx:Cross d m x):
    0<deriv (fun t=>(Saddle.chart p).tippedGap (h.widen m) (t,s*x)) (s/w-1):=by
  have he:p.field.eval (h.widen m)=0:=by rw [evalu,←h.zero,←evalu,hx.zero]
  have hh:=h.change.firstHit h.pos hx.ray.hit
  rw [hx.fix,h.ray_image,h.launch_frame] at hh
  exact Chart.tipped_increases he (mul_pos h.width hx.pos) (mul_pos h.pos hx.ray.pos) hh
end Shear

end Zephyr
end Chambers.Ascend.Dune

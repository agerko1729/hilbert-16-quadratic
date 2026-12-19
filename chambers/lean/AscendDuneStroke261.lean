import AscendDuneSail261
import AscendDunePrevious261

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

namespace Sail
open Equal (Level Sound)
open Shelf (room grade)
open Bautin.Sky.Press (V)
variable {a r s t:ℝ}
open Shelf (rate power red)
theorem rate_eq (w : Rest c) :
    Shelf.rate c= -(2*c.C*c.A+c.e)*c.direction.A-c.A*c.direction.e := by
  have := w.pos
  have := w.left
  have hk := sub_pos.mpr w.right
  simp only [Shelf.rate,Shelf.grade,Shelf.power,Shelf.red,Bautin.Sky.Press.V,Params.direction,FourCycles.Variation.b₀,FourCycles.Variation.lam,
    ←w.ceiling,ceiling,Params.t,Params.θ,Params.k]
  field_simp;ring

theorem red_rate (w : Rest c) :
    -(c.C+(1+c.q)*c.t^2)*c.direction.A-c.direction.e= -c.k*c.θ-c.β/(1+c.A) := by
  have := w.pos
  have := w.left
  have hk := sub_pos.mpr w.right
  rw [show c.β=Shelf.red c c.A c.e by
    unfold Shelf.red
    rw [c.interpolate_e w.pos w.range.2.2.2,w.pole];ring]
  unfold Shelf.red Params.direction Params.θ Params.k Params.t
  field_simp;ring


def time (c:Params) (i t:ℝ) := c.A+i*t*c.direction.A
@[simp] theorem time_zero (c:Params) (i:ℝ) : time c i 0=c.A:=by simp [time]
theorem timeD (c:Params) (i:ℝ):HasDerivAt (time c i) (i*c.direction.A) 0 := by
  unfold time
  simpa only [mul_one] using ((((hasDerivAt_id' (0:ℝ)).const_mul i).mul_const c.direction.A).const_add c.A)
theorem eD (h:Level c) (hu:Good c) (hr:room c c.A≠0) (i:ℝ) :
    HasDerivAt (fun t=>(line c (time c i t)).e) (i*(Bautin.Sky.Press.V c).2.1) 0 := by
  have hd:=timeD c i
  have hv := (speed h.toSun hr)
  have he:β c c.A=c.β:=div_mul_cancel₀ _ (Shelf.scale_pos ..).ne'
  rw [he] at hv
  have hp:=hv.comp_of_eq 0 hd (time_zero c i).symm
  apply (((hd.const_sub 1).const_mul (c.C+(1+c.q)*c.t^2)).fun_sub hp).congr_deriv
  have hm:=red_rate (hu.rest h.weak)
  rw [h.tie,mul_zero,zero_sub] at hm
  change _=i*c.direction.e
  rw [Shelf.step] at hm ⊢
  have ha:=h.pos
  field_simp at hm ⊢
  linear_combination i*hm

theorem jD (h:Level c) (hu:Good c) (hr:room c c.A≠0) (i:ℝ) :
    HasDerivAt (fun t=>(line c (time c i t)).j) (i*Shelf.rate c) 0 := by
  have hd:=timeD c i
  have hp:=hd.fun_mul ((hd.const_mul c.C).fun_add (eD h hu hr i))
  apply ((hp.const_sub ((1+c.q)*c.t^2)).add_const 0).congr_deriv
  simp only [time_zero,identity h,rate_eq (hu.rest h.weak),Bautin.Sky.Press.V]
  ring
end Sail
end Chambers.Ascend.Dune

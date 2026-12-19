import AscendDuneBerth261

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

namespace Surge
variable {t:ℝ}
def go (c : Params) (t : ℝ) : Params :=
  {c with C:=c.C+t,e:=c.e-2*c.A*t,j:=c.j+c.A^2*t}
@[simp] theorem start (c:Params) : go c 0=c := by simp [go]
theorem heading (c:Params) (t:ℝ) : (go c t).θ=c.θ+t := by
  unfold go Params.θ Params.k;dsimp;ring
theorem force (c:Params) (t y:ℝ) : (go c t).R y=c.R y+t*(y-c.A)^2 := by
  unfold go Params.R Params.xNull;dsimp;ring
theorem beta (h:Sun c) : (go c t).β=c.β+(1+c.A)*t := by
  unfold Params.β;rw [force]
  have ha:=h.pos
  unfold go;dsimp;field_simp;ring
theorem sun (h:Sun c) (ht:0≤t) (hv:t≤-c.θ) : Sun (go c t) := by
  have hq := h.left
  have hk := h.k_pos
  refine ⟨h.pos,h.left,h.right,?_,?_⟩
  · change c.C+t<0
    have hh : c.C<c.θ := by unfold Params.θ;exact lt_add_of_pos_right _ (by positivity)
    linarith only [hh,hv]
  change 0<1+4*c.k*(c.C+t)
  nlinarith only [mul_nonneg hk.le ht,h.gap]
theorem rest (h:Rest c) (ht:0≤t) (hv:t≤-c.θ) : Rest (go c t) := by
  refine ⟨sun h.toSun ht hv,?_,?_,?_⟩
  · change -(go c t).R c.A/(1+c.A)=0
    simp [force,h.flat]
  · rw [beta h.toSun]
    exact add_pos_of_pos_of_nonneg h.away (mul_nonneg (add_pos zero_lt_one h.pos).le ht)
  apply lt_of_lt_of_eq h.positive
  simp [FourCycles.Field.det,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy,vertex,go,Params.t]
  left; ring
theorem route (h:Sun c) : Continuous (fun t=>codeP (go c t)) := by
  dsimp [Shelf.code,go,Ascend.height,base,Ascend.ceiling,Params.t];fun_prop
end Surge

end Chambers.Ascend.Dune

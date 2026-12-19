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

namespace Rock
def L (c:Params) (y:ℝ) := c.C+c.t^2*((1+c.q)*(1-c.A)*y-c.q*c.A)/y^2
def H (c:Params) (y:ℝ) := c.t^2*((1+c.q)*(c.A-1)*y+2*c.q*c.A)/y^3
def B (c:Params) (y:ℝ) := (1+y)*L c y-c.β
def K (c:Params) (y:ℝ) := L c y+(1+y)*H c y
theorem force (h:Rest c) (hy:y≠0) : c.R y=(y-c.A)*B c y := by
  have ha:=h.pos
  have hq:=h.left
  have he := h.flat
  unfold B L Params.β
  dsimp [Params.R,Params.xNull,Params.t] at he ⊢
  field_simp at he ⊢
  linear_combination (1+y)*y^2*he
theorem at_root (h:Rest c) (hy:y≠0) (hv:y≠c.A) (he:c.R y=0) :
    B c y=0 ∧ slope c y=(y-c.A)*K c y := by
  have hk := (mul_eq_zero.mp ((force h hy).symm.trans he)).resolve_left (sub_ne_zero.mpr hv)
  refine ⟨hk,?_⟩
  have hh : slope c y=B c y+(y-c.A)*K c y := by
    have ha:=h.pos
    have hq:=h.left
    have he := h.flat
    unfold B K L H Params.β
    dsimp [Confinement.slope,c₁,c₂,Params.R,Params.xNull,Params.t] at he ⊢
    field_simp at he ⊢
    linear_combination y^3*he
  simpa [hk] using hh
theorem factor (h:Rest c) (hy:y≠0) :
    y^2*K c y=c.C*y^2+c.t^2*((1+2*c.q)*c.A-(1+c.q)+2*c.q*c.A/y) := by
  unfold K L H;field_simp;ring
theorem roof (h:Rest c) : c.k*c.A^2*(K c c.A-c.θ)=
    -c.t^2*((1+c.q)*c.A-c.k)*(c.q*c.A-c.k) := by
  have ha:=h.pos
  have hq:=h.left
  have hk:=h.toSun.k_pos
  change 0<1-c.q at hk
  unfold K L H Params.θ Params.k Params.t;field_simp;ring
end Rock

end Chambers.Ascend.Dune

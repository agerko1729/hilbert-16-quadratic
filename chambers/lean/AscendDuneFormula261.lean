import AscendDuneGauge261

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
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream
def D₁ (c:Params) := c.t^2*(1+c.q)*(1-c.A)
def E₁ (c:Params) := c.t^2*c.q*c.A
def V₁ (c:Params) := c.t^2*(1+2*c.q)*c.A*(1-c.A)
def P (c:Params) (y:ℝ):=(1+y)*Rock.L c y

theorem angle (h:Sun c) : c.k*(c.θ-c.C)=c.q*(1+c.q)*c.t^2 :=by
  have hq:=h.left
  have hk:=h.k_pos
  unfold Params.θ Params.t;field_simp;ring
theorem E_pos (h:Sun c):0<E₁ c:=by
  have hq:=h.left
  have hv:=h.pos
  unfold E₁ Params.t;positivity
theorem trend (c:Params) : c.A*D₁ c+(1-c.A)*E₁ c=V₁ c:=by
  unfold D₁ E₁ V₁;ring
theorem expand (hy:y≠0) : P c y=c.C*(1+y)+D₁ c+(D₁ c-E₁ c)/y-E₁ c/y^2:=by
  unfold P Rock.L D₁ E₁;field_simp;ring
theorem expand' (hy:y≠0) : Rock.K c y=c.C+(E₁ c-D₁ c)/y^2+2*E₁ c/y^3:=by
  unfold Rock.K Rock.L Rock.H D₁ E₁;field_simp;ring
theorem force (h:Sun c) (hy:y≠0) :
    c.R y=(y-c.A)*(P c y-c.β)-c.α*(1+y):=by
  have ha:=h.pos
  have hq:=h.left
  unfold P Rock.L Params.β Params.α
  dsimp [Params.R,Params.xNull,Params.t]
  field_simp;ring
theorem speed (h:Sun c) (hy:y≠0) :
    slope c y=c.C*(1+2*y-c.A)+D₁ c+V₁ c/y^2-2*c.A*E₁ c/y^3-c.α-c.β:=by
  have ha:=h.pos
  have hq:=h.left
  unfold D₁ E₁ V₁ Params.β Params.α
  dsimp [Confinement.slope,c₁,c₂,Params.R,Params.xNull,Params.t]
  field_simp;ring
theorem rise (h:Sun c) (hy:y≠0) :
    slope c y=P c y-c.β+(y-c.A)*Rock.K c y-c.α:=by
  rw [speed h hy,←trend,expand hy,expand' hy];field_simp;ring
theorem start (h:Sun c) : c.R c.A= -c.α*(1+c.A) :=by
  rw [force h h.pos.ne',sub_self,zero_mul];ring
end Stream

end Chambers.Ascend.Dune

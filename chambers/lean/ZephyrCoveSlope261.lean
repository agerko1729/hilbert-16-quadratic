import ZephyrCoveShape261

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

namespace Cove
open Arch.Knit (Key Row Vars key stem tilt put put_stem raise frame W M yard Up Window PeakLevel rail rising solve Graph raise_deriv)
open Arch.Reel (Design Pole)
open FourCycles.Confinement (Signed)
local notation "DN" => Arch.Knit.D
local notation "base" => Arch.Reel.Design.base
local notation "origin" => Arch.Knit.origin
variable {t L R:ℝ} {Y:Row→ℝ}
open Arch.Reel.Design (pressure)
variable (a:Design p) (H:Signed (field (model p)) (vertex p))
theorem press:pressure (tilt (stem p) t)=pressure (stem p)+ (p.k-p.q*p.A)*t:=by
  change Shelf.power p p.A (p.e+t)= Shelf.power p p.A p.e+ (p.k-p.q*p.A)*t
  unfold Shelf.power Shelf.red;ring
include a in
theorem positive (hz:Ascend.score p=0):0<p.k-p.q*p.A:=by
  have h:=a.weak
  have hθ:=h.angle
  have hk:=h.k_pos
  have hu:=h.pos
  have hp:0<p.k*(1+p.A)^2*p.θ:=by positivity
  unfold Ascend.score at hz
  exact pos_of_mul_pos_left (by linarith only [hz,hp]) h.away.le
theorem increase (G:Graph (DN (a.gap H)) (stem p)) (hz:Ascend.score p=0):
    0<deriv (fun t=>flip G.Y (tilt (stem p) t,0)) 0:=by
  have hd: DifferentiableAt ℝ (tilt (stem p)) 0:=by unfold Arch.Knit.tilt;fun_prop
  have hg:0<deriv (pressure ∘ tilt (stem p)) 0:=by
    rw [show pressure ∘ tilt (stem p)=(fun t=>pressure (stem p)+(p.k-p.q*p.A)*t) from funext (fun t=>press)]
    simpa using positive a hz
  have ht:Tendsto (tilt (stem p)) (𝓝 0) (𝓝 (stem p)):=by simpa using hd.continuousAt.tendsto
  have he:(fun t=>flip G.Y (tilt (stem p) t,0))=ᶠ[𝓝 (0:ℝ)](fun t=>DN (a.gap H) (origin (tilt (stem p) t))):=by
    filter_upwards [ht.eventually G.coeff] with t he
    unfold flip;rw [he,neg_neg]
  rw [he.deriv_eq]
  exact a.slope H hd (by simp) hz hg
end Cove

end Zephyr
end Chambers.Ascend.Dune

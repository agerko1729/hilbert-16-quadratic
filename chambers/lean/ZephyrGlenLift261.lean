import ZephyrGlenAllowance261
import ZephyrGlenStrict261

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
open FourCycles.Variation (κ b₀)
open Bautin.Sky.Pull (QV RV)
def dir (p:Params):Base:=(swing p,drift p p.β,0)
def velP (p:Params):Base:=speedF p (dir p)
def push (p:Params):= -Ascend.score p/(1+p.A)
theorem reframe (h:Rest p):dir p=Stream.Rill.wind p 0 (push p):=by
  unfold Stream.Rill.wind Stream.Rill.climb Stream.Rill.H total dir push
  rw [h.flat,h.pole,zero_add,show tilt p p.β=Ascend.score p from rfl]
  simp [neg_div]
theorem data (h:Rest p):velP p=(p.direction.A,p.direction.e,p.direction.j-b₀ p+push p):=by
  unfold velP speedF
  rw [reframe h,ed_eq h.toSun,jd_eq h.toSun,sub_zero]
  change (swing p,_,_)=_
  rw [swing_eq h.toSun]
theorem lift (u:Flight p) (h:Rest p) (hs:Ascend.score p<0):
    ∃l:Course.Lift u,∃r>0,∀y,0<y → r*(1+y)≤l.act (velP p) y:=by
  have hk:κ p=0:=by simp [κ,h.flat]
  have hv:0<push p:=div_pos (neg_pos.mpr hs) (add_pos zero_lt_one h.pos)
  let l:=Braid.tail u h.toSun
  apply amplify l h.toSun hv
  intro y hy
  have he:l.act (Course.wind p) y=0:=by simp [l,Braid.tail_act u h.toSun hy,Course.rem,hk]
  have hh:l.act (velP p) y=l.act (Course.wind p) y+push p:=by
    simp only [data h,Course.Lift.act,Course.signal,Course.wind,Bautin.Sky.Press.V,RV,QV,hk]
    ring
  rw [hh,he,zero_add]

end Glen

end Zephyr
end Chambers.Ascend.Dune

import ZephyrBrookTurn261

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

namespace Brook
open Stream.Rill
variable {t:ℝ}
open FourCycles.Variation (κ b₀)
open Bautin.Sky.Pull (RV QV)
variable {u:Flight p}
def reverse (l:Course.Lift u):Course.Lift u where
  f y:= -l.f y
  g y:= -l.g y
  slope y hy:=by rw [neg_div];exact (l.slope y hy).fun_neg
  bounded:=by
    obtain ⟨r,hr⟩:=l.bounded
    exact ⟨r,fun y hy=>by simpa only [mul_neg,abs_neg] using hr y hy⟩
theorem data (h:High p):V p=(-p.direction.A,-p.direction.e+push p,-(p.direction.j-b₀ p)+push p):=by
  have hz:V p= -speedF p (Stream.Rill.wind p (push p) (-push p)):=by
    unfold V dir speedF jd ed
    ext <;> dsimp <;> ring
  rw [hz,speedF,ed_eq h.toSun,jd_eq h.toSun]
  change -(swing p,_,_)=_
  rw [swing_eq h.toSun];ext <;> dsimp <;> ring
theorem lift (u:Flight p) (h:High p):
    ∃l:Course.Lift u,∃r>0,∀y,0<y → r*(1+y)≤l.act (V p) y:=by
  have hk:κ p=0:=by unfold κ;rw [Stream.start h.toSun,h.pole];simp
  let l:=Braid.tail u h.toSun
  refine ⟨reverse l,push p,edge h,fun y hy=>?_⟩
  have he:l.act (Course.wind p) y=0:=by simp [l,Braid.tail_act u h.toSun hy,Course.rem,hk]
  have hh:(reverse l).act (V p) y=push p*(1+y)-l.act (Course.wind p) y:=by
    simp only [data h,Course.Lift.act,Course.signal,Course.wind,Bautin.Sky.Press.V,RV,QV,hk,reverse]
    ring
  rw [hh,he,sub_zero]

end Brook

end Zephyr
end Chambers.Ascend.Dune

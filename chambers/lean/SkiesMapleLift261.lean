import SkiesMapleCover261
import AscendDuneCoursePace261
import AscendRoofBound261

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
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open Bautin.Sky (Mantle)
open Bautin.Sky.Pull (edited recoil)
variable {u:Flight p}
theorem Lift.mantle (h:Lift u) (hp:Sun c) (hq:c.q=p.q) (hx:∀y,0<y→h.load c x y<0):
    ∃v:Mantle c,v.tangent=h.left x:=by
  obtain ⟨B,hB⟩:=h.bounded
  obtain ⟨h₁,h₂⟩:=Bautin.Sky.Pull.edit (g:=h.f) x u.tangent_bound u.end_high (fun _ hy=>(hB _ hy).1)
  obtain ⟨h₃,h₄⟩:=Bautin.Sky.Pull.edit (g:=h.g) x u.ratio_bound u.ratioTerm_high (fun _ hy=>(hB _ hy).2)
  have hk:p.k=c.k:=by unfold Params.k;rw [hq]
  have hs:=(u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  exact ⟨⟨hp,Bautin.Sky.slope u.b,hk ▸ hs,h.left x,h.right x,fun hy=>h.rate x hy,
    h₁,h₃,h₂,h₄,fun _ hy=>sub_neg.mp (hx _ hy)⟩,rfl⟩
end Course
end Chambers.Ascend.Dune


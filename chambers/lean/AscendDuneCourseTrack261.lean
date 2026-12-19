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

open Bautin.Sky (Lee)
open Bautin.Sky.Pull (edited recoil)
variable {u:Flight p} {d:Base} {a r:ℝ} {g:ℝ→Params}
theorem Lift.rate (h:Lift u) (x:ℝ) (hy:0<y) :
    HasDerivAt (h.left x) (h.right x y/y) y:=by
  apply ((u.tangent_rate hy).fun_add ((h.slope _ hy).const_mul x)).congr_deriv
  unfold right edited;ring
theorem Lift.trend (hg:Track g d a t) {u:Flight (g t)} (h:Lift u)
    (hs:s=1 ∨ s= -1) (hr:0<r) (he:∀y,0<y → r*(1+y)≤s*h.act d y) :
    ∀ᶠx in 𝓝[<] t,∀y,0<y → s*h.load (g x) (pace g d t x) y<0:=by
  obtain ⟨B,hB⟩:=h.bounded
  have hc:∃M,∀y,0<y→s*recoil (g t) d (h.f y) (h.g y) y≤M:=by
    rcases hs with rfl|rfl
    · obtain ⟨M,_,hM⟩:=Bautin.Sky.Pull.upper_rem (g t) d B
      exact ⟨M,fun y hy=>by rw [one_mul]; exact hM _ _ _ hy (hB y hy).1 (hB y hy).2⟩
    obtain ⟨M,_,hM⟩:=Bautin.Sky.Pull.remainder (g t) d B
    exact ⟨M,fun y hy=>by linarith only [hM _ _ _ hy (hB y hy).1 (hB y hy).2]⟩
  obtain ⟨M,hM⟩:=hc
  filter_upwards [hg.press hr M s] with x hx y hy
  rw [h.press (hg.q x) (hg.C x) (hg.height x) hy]
  linarith only [mul_neg_of_neg_of_pos hx.2.1 hy,hx.2.2,
    mul_le_mul_of_nonneg_left (hM _ hy) (sq_nonneg (pace g d t x)),
    mul_le_mul_of_nonpos_left (he _ hy) hx.1.le]

theorem Lift.roof (h:Lift u) (hp:LargerSide c) (hq:c.q=p.q) (hC:c.C=p.C)
    (hx:∀y,0<y→h.load c x y<0) : Nonempty (Roof c):=by
  obtain ⟨B,hB⟩:=h.bounded
  obtain ⟨h₁,h₂⟩:=Bautin.Sky.Pull.edit (g:=h.f) x u.tangent_bound u.end_high (fun _ hy=>(hB _ hy).1)
  obtain ⟨h₃,h₄⟩:=Bautin.Sky.Pull.edit (g:=h.g) x u.ratio_bound u.ratioTerm_high (fun _ hy=>(hB _ hy).2)
  exact ⟨⟨hp,p,hq,hC,u,h.left x,h.right x,fun hy=>h.rate x hy,h₁,h₃,h₂,h₄,fun _ hy=>sub_neg.mp (hx _ hy)⟩⟩
theorem Lift.lee (h:Lift u) (hp:Sun c) (hq:c.q=p.q) (hx:∀y,0<y→0<h.load c x y):
    ∃v:Lee c,v.tangent=h.left x:=by
  obtain ⟨B,hB⟩:=h.bounded
  obtain ⟨h₁,h₂⟩:=Bautin.Sky.Pull.edit (g:=h.f) x u.tangent_bound u.end_high (fun _ hy=>(hB _ hy).1)
  obtain ⟨h₃,h₄⟩:=Bautin.Sky.Pull.edit (g:=h.g) x u.ratio_bound u.ratioTerm_high (fun _ hy=>(hB _ hy).2)
  have hk:p.k=c.k:=by unfold Params.k;rw [hq]
  have hs:=(u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  exact ⟨⟨hp,Bautin.Sky.slope u.b,hk ▸ hs,h.left x,h.right x,fun hy=>h.rate x hy,
    h₁,h₃,h₂,h₄,fun _ hy=>sub_pos.mp (hx _ hy)⟩,rfl⟩
end Course
end Chambers.Ascend.Dune

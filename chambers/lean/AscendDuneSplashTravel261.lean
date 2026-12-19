import AscendDuneSplashEdit261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

open Bautin.Sky.Pull (recoil)
def frozen (g:ℝ→Params) (t s:ℝ):={g s with C:=(g t).C}
structure Travel (g:ℝ→Params) (d:Base) (k a t:ℝ):Prop where
  hold:Track (frozen g t) d a t
  C:HasDerivAt (fun t=>(g t).C) (a*k) t

theorem Travel.flip (h:Travel g d k a t) (hp:0<(g t).A):
    Travel (fun x=>(g x).flipped) (turned (g t) d) ((g t).A^2*k) (a/(g t).A^2) t:=by
  refine ⟨h.hold.flipped hp,h.C.congr_deriv ?_⟩
  field_simp
theorem changed (l:Lift u) (c:Params) (x y:ℝ):
    l.load c x y=(c.C-p.C)*y^2+l.load {c with C:=p.C} x y:=by
  unfold Lift.load
  generalize l.left x y=m;generalize l.right x y=n
  simp only [res,Flight.run,off,Bautin.Sky.dip,Bautin.Sky.g,Params.k];ring
theorem Travel.trend (h:Travel g d k a t) {u:Flight (g t)} (l:Lift u)
    {r:ℝ} (hr:0<r) (he:∀y,0<y→ r*(1+y)^2≤k*y^2+l.act d y):
    ∀ᶠx in 𝓝[<] t,∀y,0<y→l.load (g x) (pace g d t x) y<0:=by
  let c:=pace g d t
  have hc:HasDerivAt c a t:=h.hold.paceD
  have h₀:c t=0:=Course.pace_same ..
  have hC:HasDerivAt (fun x=>(g x).C-(g t).C-c x*k+c x*r) (a*r) t:=by
    apply (((h.C.sub_const _).fun_sub (hc.mul_const _)).fun_add (hc.mul_const _)).congr_deriv;ring
  obtain ⟨B,hB⟩:=l.bounded
  obtain ⟨M,_,hM⟩:=Bautin.Sky.Pull.upper_rem (g t) d B
  filter_upwards [h.hold.press hr M 1,precedes hC (mul_pos h.hold.pos hr) (by simp [h₀])] with x hx hC y hy
  change c x<0 ∧ 1*((g x).e-(g t).e-c x*d.2.1)+c x*r<0 ∧
    1*((g x).j-(g t).j-c x*d.2.2)+c x*r+c x^2*M<0 at hx
  have hP:=l.press (c:=frozen g t x) (d:=d) (x:=c x) (h.hold.q x) rfl (h.hold.height x) hy
  rw [changed l]
  change _+l.load (frozen g t x) (c x) y<0
  rw [hP]
  simp only [frozen]
  have hR:=hM _ _ _ hy (hB y hy).1 (hB y hy).2
  linarith only [mul_neg_of_neg_of_pos hx.2.1 hy,hx.2.2,
    mul_neg_of_neg_of_pos hC (sq_pos_of_pos hy),mul_nonpos_of_nonpos_of_nonneg hx.1.le (mul_nonneg hr.le hy.le),
    mul_le_mul_of_nonneg_left hR (sq_nonneg (c x)),mul_le_mul_of_nonpos_left (he _ hy) hx.1.le]
theorem canopy (l:Lift u) (hp:LargerSide c) (hq:c.q=p.q) (hx:∀y,0<y→l.load c x y<0):
    ∃v:Bautin.Sky.Canopy c,v.tangent=l.left x:=by
  obtain ⟨B,hB⟩:=l.bounded
  obtain ⟨h₁,h₂⟩:=Bautin.Sky.Pull.edit (g:=l.f) x u.tangent_bound u.end_high (fun _ hy=>(hB _ hy).1)
  obtain ⟨h₃,h₄⟩:=Bautin.Sky.Pull.edit (g:=l.g) x u.ratio_bound u.ratioTerm_high (fun _ hy=>(hB _ hy).2)
  have hk:p.k=c.k:=by unfold Params.k;rw [hq]
  have hs:=(u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  exact ⟨⟨hp,Bautin.Sky.slope u.b,hk ▸ hs,l.left x,l.right x,fun hy=>l.rate x hy,
    h₁,h₃,h₂,h₄,fun _ hy=>sub_neg.mp (hx _ hy)⟩,rfl⟩
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

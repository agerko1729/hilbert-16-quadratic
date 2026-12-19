import AscendDuneLoomJoint261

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

namespace Wall
open Bautin.Sky (slope first_sign dual_rail first_weight res_expand)
theorem facing {a : FourCycles.Positive.Profile} (h : LargerSide p) (hb : Ascend.FullBox p a)
    (u : Flight p.flipped) (hs : 0≤railB p (slope u.b)) : ∃ b, ChamberMixed.Wall a b := by
  let m := slope u.b
  let c := 1+2*p.q
  let b := 1+p.q-p.k*c*m
  have hq := h.left
  have hk := sub_pos.mpr h.right
  have hc : 0<c := by unfold c;positivity
  obtain ⟨_,he,hi,_⟩ := u.north.shape hk u.good.endneg
  change p.k*m^2-m=p.C at he
  change 2*p.k*m<1 at hi
  have hl : 1/2<b := by
    have hx := mul_lt_mul_of_pos_right hi hc
    unfold b c at *
    linarith only [hx]
  have hn : b*(1-b)= -p.θ*p.k*c^2 := by
    unfold Params.θ b c
    rw [←he]
    unfold Params.k
    field_simp
    ring
  have hv : 0<1-b := pos_of_mul_pos_right
    (hn.trans_gt (mul_pos (mul_pos (neg_pos.mpr h.theta) hk) (sq_pos_of_pos hc))) (by linarith)

  have hj:=congrArg (fun v:Base=>v.2.1) (lift_eq h.hp hb.toRepresents)
  change weight p*(1-p.A)-p.θ*(a.ρ-a.S)=p.e at hj
  have hr:p.k*c^2*railB p m=(1-b)*(2*(1-p.A)-b*(a.S-a.ρ)):=by
    rw [show (1-b)*(2*(1-p.A)-b*(a.S-a.ρ))=(1-b)*(2*(1-p.A))-b*(1-b)*(a.S-a.ρ) by ring,hn]
    unfold railB
    rw [←hj]
    simp only [off,weight,b,c,Params.t,Params.k]
    field_simp;ring
  have hh:0≤p.k*c^2*railB p m:=mul_nonneg (mul_nonneg hk.le (sq_nonneg c)) hs
  rw [hr] at hh
  refine ⟨b,hl.le,sub_nonneg.mp hv.le,.inr ?_⟩
  rw [hb.A]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hv)

theorem either (w:LargerSide p) (h:FullBox p b) (u:Flight p.flipped):∃r,ChamberMixed.Wall b r:=by
  rcases le_or_gt u.firstValue (Bautin.Sky.slope u.b) with he|he
  · exact Bautin.Sky.at_wall w h u (Bautin.Sky.front_cut w u he)
  have hs:railB p.flipped (Bautin.Sky.slope u.b)<0:=(u.west_sign he).2
  rw [(dual_rail w _).2] at hs
  apply facing w h u
  by_contra! hn
  exact hs.not_ge (div_nonneg (neg_nonneg.mpr hn.le) w.pos.le)

theorem force (w:LargerSide p) (h:FullBox p b) (u:Flight p.flipped) (j:Red p m x):
    ChamberMixed.Box p ∧ sunken p≤p.e:=by
  obtain ⟨_,hB⟩:=either w h u
  have hv:=mul_neg_of_pos_of_neg (add_pos zero_lt_one w.pos) (alpha j w)
  rw [h.toRepresents.shift_eq] at hv
  have hj:=pos_of_mul_neg_right (neg_of_mul_neg_left hv (add_pos w.pos b.S_pos).le) (neg_neg_of_pos b.u_pos).le
  obtain ⟨G,P,r,hg,_,he,hs⟩:=middle j.edge j.kink
  exact ⟨ChamberMixed.from_wall w.hp h.toRepresents hj w.contrast.le hg he hs hB,h.wall_margin w hB⟩
end Wall
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune

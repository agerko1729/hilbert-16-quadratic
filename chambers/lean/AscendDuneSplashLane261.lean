import AscendDuneSplashPath261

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

def I (p:Params):=Icc (idx p) p.A
namespace Up
variable (h:Up p)
include h
theorem lowA:0< idx p:=div_pos h.k_pos h.left
theorem pole_angle:angl p (idx p)=0:=by
  have hq:=h.left
  simp [angl,FourCycles.One.index,mul_div_cancel₀ _ hq.ne']
theorem bounds:StrictAntiOn (angl p) (I p):=by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun x hx=>(h.angleD (h.lowA.trans_le hx.1) hx.2).continuousAt.continuousWithinAt
  intro x hx
  have hx:=interior_subset hx
  have hy:=h.lowA.trans_le hx.1
  rw [(h.angleD hy hx.2).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (h.ratio hy hx.2)) (h.gain hy hx.2)
theorem index_angle (hx:x∈I p) (ha:idx p<x):angl p x<0:=
  (h.bounds ⟨le_rfl,h.tall.le⟩ hx ha).trans_eq h.pole_angle
theorem shifted (hx:x∈I p):Sun (shift p x):=by
  apply Surge.sun h.toSun
  · exact sub_nonneg.mpr (h.start_angle.symm.trans_le (h.bounds.antitoneOn hx ⟨h.tall.le,le_rfl⟩ hx.2))
  have hh:angl p x≤0:=(h.bounds.antitoneOn ⟨le_rfl,h.tall.le⟩ hx hx.1).trans_eq h.pole_angle
  linarith only [hh]
theorem params (hx:x∈I p):Sun (route p x) ∧ (route p x).α=0 ∧ (route p x).β=beta p x ∧ (route p x).θ=angl p x:=by
  have hy:=h.lowA.trans_le hx.1
  have hr:=h.shifted hx
  obtain ⟨ha,hb⟩:=Arch.zeros (b:=beta p x) hr hy
  refine ⟨Arch.sun hr hy,ha,hb,?_⟩
  change (Surge.go p (angl p x-p.θ)).θ=_
  rw [Surge.heading];ring
theorem level:Equal.Level (route p (idx p)):=by
  obtain ⟨hs,ha,hb,ht⟩:=h.params ⟨le_rfl,h.tall.le⟩
  exact ⟨hs,ha,ht.trans h.pole_angle,hb.trans_gt (h.positive_beta _)⟩
theorem good (hx:x∈I p):Good (route p x):=by
  obtain ⟨hs,ha,hb,ht⟩:=h.params hx
  rcases hx.1.eq_or_lt with rfl|hl
  · exact Equal.central h.level (by change 3*(1-p.q)-2≤0;linarith only [h.high]) rfl
  have hu:Channel.Lane (route p x):=⟨hs,ht.trans_lt (h.index_angle hx hl),ha.le,hb.trans_gt (h.positive_beta _)⟩
  have hh:=Arch.tail h.toSun hl
  have hy:=h.lowA.trans hl
  have he:0≤lo (route p x):=by change 0≤(1+p.q)*x-p.k;linarith only [hh,hy]
  exact hu.bay (hu.front he) (hu.rear (h.clear hx.2).le)
theorem value (hx:x∈I p):Ascend.score (route p x)=0:=by
  obtain ⟨_,_,hb,ht⟩:=h.params hx
  unfold Ascend.score
  rw [hb,ht]
  change (p.q*x-p.k)*beta p x+p.k*(1+x)^2*angl p x=0
  have hy:=h.lowA.trans_le hx.1
  have hk:=h.k_pos
  unfold angl;field_simp;ring
theorem ascends (hx:x∈I p) (hl:idx p<x):Up (route p x):=by
  obtain ⟨_,ha,_,ht⟩:=h.params hx
  exact ⟨(h.good hx).rest ha,ht.trans_lt (h.index_angle hx hl),h.value hx,sub_pos.mp (h.margin hx.2)⟩
end Up
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

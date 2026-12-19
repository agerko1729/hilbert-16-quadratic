import AscendDuneSplashStep261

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

namespace Squeeze
open Bautin.Sky (slope Canopy res_expand)
local notation "N"=>Bautin.Sky.slope
theorem pos (h:railA p a=0) (w:LargerSide p):0<p.k*(1+2*p.q)*a-p.q:=by
  have hq:=w.left
  have hk:0<p.k:=sub_pos.mpr w.right
  have hu:p.C=p.k*a^2-a:=by have hh:=h;unfold railA at hh;linarith only [hh]
  have he:0<(p.k*(1+2*p.q)*a-p.q)*(1+p.q-p.k*(1+2*p.q)*a):=by
    rw [show (p.k*(1+2*p.q)*a-p.q)*(1+p.q-p.k*(1+2*p.q)*a)= -p.θ*p.k*(1+2*p.q)^2 by
      unfold Params.θ;rw [hu];field_simp;ring]
    have ht:=neg_pos.mpr w.theta
    positivity
  nlinarith only [he,sq_nonneg (p.k*(1+2*p.q)*a-p.q)]


def depth (p:Params) (a:ℝ):=(a+p.t)*p.A-p.t/(1+p.q)
theorem deep (h:Up p) (ha:railA p a=0):0<depth p a ∧ p.q*p.t<p.k*a:=by
  have hq:=h.left
  have hk:=h.k_pos
  have ht:0<p.t:=by unfold Params.t;positivity
  have hv:=pos ha h.side
  have hg:p.q*p.t<p.k*a:=by
    unfold Params.t;field_simp;linarith only [hv]
  have hw:0<a:=pos_of_mul_pos_right ((mul_pos hq ht).trans hg) hk.le
  have hy:p.k<p.A*p.q:=(div_lt_iff₀ hq).mp h.tall
  have hh:p.t<a*p.A:=(mul_lt_mul_iff_left₀ hq).mp (by nlinarith only [hg,mul_lt_mul_of_pos_left hy hw])
  have he:p.t/(1+p.q)≤p.t:=div_le_self ht.le (by linarith)
  exact ⟨by unfold depth;linarith only [he,hh,mul_pos ht h.pos],hg⟩
theorem force (h:Up p) (ha:railA p a=0):
    res p a p.A<0 ∧ 0<Flight.run p a p.A:=by
  have hq:=h.left
  have hr:Flight.run p a p.A=depth p a*p.A:=by
    unfold Flight.run depth off Bautin.Sky.dip Bautin.Sky.g Params.t;field_simp;ring
  have he:res p a p.A=depth p a*p.A*(p.q*p.t-p.k*a):=by
    unfold res
    rw [←h.toRest.ceiling]
    unfold depth off Bautin.Sky.dip Bautin.Sky.g ceiling Params.t Params.k;field_simp;ring
  obtain ⟨hv,hg⟩:=deep h ha
  have hu:=mul_pos hv h.pos
  rw [hr,he];exact ⟨mul_neg_of_pos_of_neg hu (sub_neg.mpr hg),hu⟩
def slow (p:Params):=(1-Real.sqrt (1+4*p.k*p.C))/(2*p.k)
theorem root (h:Sun p):railA p (slow p)=0 ∧ 2*p.k*slow p<1:=by
  have hk:=h.k_pos
  have hh:=Real.sq_sqrt h.gap.le
  have hv:=Real.sqrt_pos.mpr h.gap
  unfold railA slow
  constructor
  · generalize Real.sqrt (1+4*p.k*p.C)=r at hh ⊢
    field_simp;nlinarith only [hh]
  rw [mul_div_cancel₀ _ (show 2*p.k≠0 by positivity)];linarith
theorem match_slope (h:Sun p) (u:Flight p):N u.b=slow p:=by
  obtain ⟨he,hl⟩:=root h
  have hv:2*p.k*N u.b<1:=(u.north.shape h.k_pos h.down).2.2.1
  rw [u.rail_gap] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by linarith only [hv,hl]))).symm
end Squeeze
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

import AscendDuneChanneled261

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

namespace Channel
open Dune.Stream (lo hi)
open Bautin.Sky (Mismatch)
variable {t:ℝ}

namespace Lane
variable (h:Lane c)
include h
theorem back_slope (he:hi c≤0) : c.C<c.A*(c.A-1)*c.t-3*c.q*c.A^2*c.t^2:=by
  have hk:=h.toSun.k_pos
  have hq:=h.left
  have ha:=h.pos
  have h₁:=Stream.angle h.toSun
  have hr:0≤c.k*c.A-c.q:=by unfold hi at he;linarith only [he]
  have ht:(1+2*c.q)*c.t^2=c.t:=by unfold Params.t;field_simp
  have hv:c.k*(c.A*(c.A-1)*c.t-3*c.q*c.A^2*c.t^2-c.C)=
      c.t^2*(-hi c)*(c.k*c.A-c.q)-c.k*c.θ:=by
    unfold hi Params.k at *
    linear_combination h₁ - (1-c.q)*c.A*(c.A-1)*ht
  exact sub_pos.mp (pos_of_mul_pos_right (hv.symm ▸ (sub_pos.mpr
    ((mul_neg_of_pos_of_neg hk h.turn).trans_le (mul_nonneg (mul_nonneg (sq_nonneg _) (neg_nonneg.mpr he)) hr)))) hk.le)
theorem opposite (he:hi c≤0) (hx:1<x) (hz:c.R (-x)=0):0<slope c (-x):=by
  have hp:=zero_lt_one.trans hx
  have hq:=h.left
  have ha:=h.pos
  have hu:=h.back_slope he
  let a:=c.A*(c.A-1)*c.t
  let b:=c.q*c.A^2*c.t^2
  have ht:0≤b:=by unfold b;positivity
  have hw:0<c.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one ha)).mp h.away
  have hv:x^3*((x-1)*slope c (-x)+c.R (-x)-c.R (-1))=(x-1)^2*(-c.C*x^3+a*x-b*(x+2)):=by
    unfold a b Confinement.slope c₁ c₂ Params.R Params.xNull Params.t
    field_simp;ring
  have hd:0< -c.C*x^3+a*x-b*(x+2):=by
    have hu:c.C<a-3*b:=by unfold a b;linarith only [hu]
    have hb:0<x^2-1:=by nlinarith only [hx]
    linarith only [mul_pos (sub_pos.mpr hu) hp,mul_nonneg ht (sub_nonneg.mpr hx.le),
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h.down hp) hb]
  rw [hz] at hv
  have h₀:=pos_of_mul_pos_right (hv.symm ▸ mul_pos (sq_pos_of_pos (sub_pos.mpr hx)) hd) (pow_nonneg hp.le 3)
  exact pos_of_mul_pos_right (a:=x-1) (by linarith only [hw,h₀]) (sub_nonneg.mpr hx.le)
theorem inflow (hy:y< -1) (hz:c.R y=0):0<slope c y:=by
  rcases le_total 0 (hi c) with hh|hh
  · exact h.low hh hy.le hz
  simpa only [neg_neg] using h.opposite (x:= -y) hh (by linarith only [hy]) (by rwa [neg_neg])
theorem bay (hp:Stream.Entry c) (hm:Stream.Exit c) : Good c:=by
  refine ⟨h.toSun,?_,h.away,h.toSun.rear⟩
  intro m he
  rw [←determinant]
  obtain ⟨hn,_,h₀,hz,_⟩ := station h.toSun ((evalu ..).trans he)
  rw [hz]
  rcases hn.lt_or_gt with hy|hy
  · have hv:m.2< -1 := lt_of_not_ge fun hh=>(hm _ hh hy).ne' h₀
    exact mul_pos (neg_pos.mpr hy) (h.inflow hv h₀)
  apply mul_pos_of_neg_of_neg (neg_neg_of_pos hy)
  rcases lt_trichotomy m.2 c.A with hh|hh|hh
  · exact ((hp.1 _ hy hh).ne' h₀).elim
  · rw [hh] at h₀ ⊢
    exact hp.2 h₀
  exact h.out hh h₀
end Lane
end Channel

end Chambers.Ascend.Dune

import AscendDuneArchRide261
import AscendDuneArchScale261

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

local notation "idx" => FourCycles.One.index
theorem shift (h:Near f c) (he:Zone c) (hq:c.q≤1/3) (ha:c.A≤ idx c):Balance.Home false f:=by
  let g:=fun q:ℝ=>((q,c.C),(codeP c).2)
  have hc:Continuous g:=by unfold g;fun_prop
  have hv:g c.q=codeP c:=rfl
  have hw:Tendsto g (𝓝[<] c.q) (𝓝 (codeP c)):=by
    rw [←hv];exact hc.continuousAt.mono_left nhdsWithin_le_nhds
  obtain ⟨q,hq',hh⟩:=((show ∀ᶠq in 𝓝[<] c.q,q<c.q from eventually_mem_nhdsWithin).and
    (hw.eventually (h.stays he))).exists
  have hs:=hh h.toWeak.rest.level
  apply hs.base ⟨hq'.trans_le hq,?_⟩
  have hv:0<q:=hs.left
  change c.A<(1-q)/q
  apply (lt_div_iff₀ hv).mpr
  have ha: c.A*c.q≤1-c.q:=(le_div_iff₀ h.left).mp ha
  linarith only [ha,hq',mul_lt_mul_of_pos_left hq' h.pos]
theorem easy (h:Near f c) (hq:c.q≤1/3) (ha:c.A≤ idx c):Balance.Home false f:=by
  have he:Ascend.score c<0:=by
    have hk:=h.toSun.k_pos
    have hp:=h.pos
    have hb:=h.away
    unfold Ascend.score
    have he:c.q*c.A-c.k≤0:=by linarith only [(le_div_iff₀ h.left).mp ha]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg he hb.le)
      (mul_neg_of_pos_of_neg (by positivity) h.angle)
  exact shift h (.inr ⟨.inl hq,he⟩) hq ha
theorem index_high (h:Sun c) (hq:c.q≤1/3):2≤ idx c:=by
  apply (le_div_iff₀ h.left).mpr
  unfold Params.k;linarith only [hq]
theorem large_guarded (h:Sun c) (hq:c.q≤1/3) (ha:idx c<c.A):Guarded c:=by
  have he:=index_high h hq
  have hm:largeRadius c≤ idx c:=by
    unfold largeRadius
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [he]
  refine ⟨?_,.inr (hm.trans_lt ha)⟩
  unfold lo
  linarith only [(div_lt_iff₀ h.left).mp ha,h.pos]
theorem zone (h:Sun c) (hq:c.q≤1/3) (ht:c.θ<0) (hb:0<c.β):Zone c:=by
  rcases le_or_gt c.A (idx c) with he|he
  · have hm:c.q*c.A-c.k≤0:=by linarith only [(le_div_iff₀ h.left).mp he]
    have hk:=h.k_pos
    have hp:=h.pos
    exact .inr ⟨.inl hq, add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hm hb.le)
      (mul_neg_of_pos_of_neg (by positivity) ht)⟩
  exact .inl (large_guarded h hq he)
theorem large_quiet (h:Sun c) (hq:c.q≤1/3) (ht:c.θ<0) (hb:0<c.β) (hs:0≤Ascend.score c):
    2*c.A*(-c.θ)<c.β:=by
  have hu:=neg_pos.mpr ht
  have hk:=h.k_pos
  have ha:=h.pos
  have hh:2*c.q≤c.k:=by unfold Params.k;linarith only [hq]
  apply lt_of_mul_lt_mul_left _ (mul_pos h.left ha).le
  unfold Ascend.score at hs
  linarith only [hs,mul_le_mul_of_nonneg_right hh (show 0≤c.A^2*(-c.θ) by positivity),
    mul_pos hk (mul_pos (show 0<1+2*c.A by positivity) hu),mul_pos hk hb]
end Arch
end Chambers.Ascend.Dune

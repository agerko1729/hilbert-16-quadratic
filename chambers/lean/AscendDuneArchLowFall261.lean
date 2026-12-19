import AscendDuneArchLow261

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

theorem low_shrink (h:Near f c) (hq:c.q≤1/3) (ha:idx c≤c.A)
    (hs:Ascend.score c≤0) (hv:2*c.A*(-c.θ)≤c.β):Balance.Home false f:=by
  have hm:=index_high h.toSun hq
  let g:=scale c
  have ht:Near f (g c.A):=by simpa [g,scaled h.toWeak.rest]
  have hw:Near f (g (idx c)):=by
    apply ht.ride isPreconnected_Icc ⟨ha,le_rfl⟩ ⟨le_rfl,ha⟩ (scale_reg c).continuousOn
    intro x hx
    have ha:2≤x:=hm.trans hx.1
    have hb:1≤x:=by linarith
    have hh:0<x:=zero_lt_one.trans_le hb
    have hu:Sun (scale c x):=sun h.toSun hh
    have hl:=enough h.toGood h.angle h.pole hh hx.2 (Stream.wide hu hb)
    have hr:=hl.rest (zeros h.toSun hh).1
    have hs:=score_scale h.toWeak.rest hb hx.2 hs
    have hf:Quiet (scale c x):=by
      unfold Quiet
      rw [show (scale c x).β=x/c.A*c.β from (zeros h.toSun hh).2]
      change 3*(-c.θ)≤x/c.A*c.β
      rw [div_mul_eq_mul_div,le_div_iff₀ h.pos]
      linarith only [mul_le_mul_of_nonneg_left hv hh.le,
        mul_le_mul_of_nonneg_right (show 3≤2*x by linarith) (mul_pos h.pos (neg_pos.mpr h.angle)).le]
    refine ⟨⟨hl,h.angle,hr.pole,?_⟩,zone hu hq h.angle hl.away⟩
    exact fun hn=>(hu.emits hl.pure hn).elim (soft hr h.angle (.inl hq) hs) (rear hr h.angle hf)
  exact easy hw hq le_rfl
theorem low_fall (h:Near f c) (hq:c.q≤1/3) (hs:Ascend.score c≤0):Balance.Home false f:=by
  rcases le_or_gt c.A (idx c) with ha|ha
  · exact easy h hq ha
  rcases le_total (2*c.A*(-c.θ)) c.β with hv|hv
  · exact low_shrink h hq ha.le hs hv
  let w:=point c c.A (2*c.A*(-c.θ))
  have hp:Good w:=above h.toGood h.pole h.angle hv
  have hd:2*w.A*(-w.θ)=w.β:=(zeros h.toSun h.pos).2.symm
  have hw:Ascend.score w≤0:=le_of_not_gt fun he=>
    (large_quiet hp.toSun hq h.angle hp.away he.le).ne hd
  have ht:=h.adjust (zone h.toSun hq h.angle h.away) (.inl hq) hs hv hw (zone hp.toSun hq h.angle hp.away)
  exact low_shrink ht hq ha.le hw hd.le
end Arch
end Chambers.Ascend.Dune

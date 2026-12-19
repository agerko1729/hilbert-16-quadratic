import AscendDuneRillSeed261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

structure Slim (c:Params):Prop extends Narrow c where
  focal:c.A<1→0<W₁ c∧0≤gauge c
theorem Slim.away (h:Slim p):0<p.β:=by
  linarith only [h.margin,h.trace,mul_pos h.turn (add_pos zero_lt_one h.pos)]
theorem Seed.slim (h:Seed p):Slim p:=by
  refine ⟨⟨h.toSun,h.angle,h.pole.le,h.course.margin.le⟩,fun _=>⟨h.front,?_⟩⟩
  unfold gauge;rw [h.pole,zero_add]
  exact sub_nonneg.mpr h.value.ge
theorem curved (h:Sun c) (hg:0≤gauge c) (hb:0<W₁ c) (hu:0≤U₁ c) (hy:c.A<y) : slope c y<0:=by
  have hpos:=h.pos.trans hy
  have ha:=h.pos
  have hq:=h.left
  let x:=y-c.A
  have hx:0<x:=sub_pos.mpr hy
  have hh:=X_pos h hu hb
  have he:=derivative_id h hpos.ne' (show x=y-c.A from rfl)
  have hd:0< -c.C:=neg_pos.mpr h.down
  have ht:W₁ c*slope c y+gauge c<0:=by
    apply neg_of_mul_neg_right (a:=y^3) _ (by positivity)
    rw [he]
    linarith only [show 0<2*(-c.C)*W₁ c*x^3*(x+2*c.A) by positivity,
      show 0≤X₁ c*x^2*(x+3*c.A) by positivity,
      show 0≤U₁ c*c.A*((2*c.A*c.q+3*c.A+2*c.q+1)*x+c.A*(c.A+1)) by positivity]
  exact neg_of_mul_neg_right (by linarith only [ht,hg]) hb.le

theorem inflow (h:Narrow c) (hy:y< -1) (he:c.R y=0) : 0<slope c y:=by
  have hv:y<0:=by linarith
  have hp:0<c.A-y:=by linarith only [h.pos,hv]
  rw [force h.toSun hv.ne] at he
  have hb:c.α+c.β≤P c y := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg h.trace (add_pos zero_lt_one h.pos).le]
  have hh:c.θ<P c y:=by linarith only [h.margin,mul_pos h.turn h.pos,hb]
  rw [Stream.rise h.toSun hv.ne]
  by_contra! hd
  have hk:0≤Rock.K c y:=nonneg_of_mul_nonneg_right (a:=c.A-y) (by linarith only [hd,hb]) hp
  have hr:=tail h.toSun (x:= -y) (by linarith) (by rwa [neg_neg]) (by rw [neg_neg];exact h.turn.trans hh)
  rw [neg_neg] at hr
  exact hh.not_ge hr

theorem convex (h:Narrow c) (hh:U₁ c≤0) (hy:c.A<y) (he:c.R y=0) : slope c y<0:=by
  have hp:=h.pos.trans hy
  have hn:=decrease h.toSun h.pos hy
  rw [center h.toSun] at hn
  have hd:=neg_of_mul_neg_right (hn.trans_le hh) (sq_nonneg y)
  rw [force h.toSun hp.ne'] at he
  have ha:=mul_nonpos_of_nonpos_of_nonneg h.trace (add_pos zero_lt_one h.pos).le
  have hb:P c y-c.β-c.α≤0:=nonpos_of_mul_nonpos_right (a:=y-c.A) (by linarith only [ha,he]) (sub_pos.mpr hy)
  rw [Stream.rise h.toSun hp.ne']
  linarith only [hb,mul_neg_of_pos_of_neg (sub_pos.mpr hy) hd]

theorem far (h:Narrow c) (ha:1≤c.A) (hy:c.A≤y) : slope c y<0 :=by
  have hp:=h.pos.trans_le hy
  have hq:=h.left
  have hn:=sub_nonpos.mpr ha
  have hv:=h.pos
  have he:=E_pos h.toSun
  have hd:D₁ c≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
  have hg:V₁ c≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
  have ht:=mul_neg_of_neg_of_pos h.down (show 0<1+2*y-c.A by linarith only [hy,hp])
  rw [speed h.toSun hp.ne']
  linarith only [hd,ht,div_nonpos_of_nonpos_of_nonneg hg (sq_nonneg y),show 0<2*c.A*E₁ c/y^3 by positivity,
    h.margin,mul_nonneg h.turn.le (add_pos zero_lt_one hv).le]


theorem Slim.outflow (h:Slim c) (hy:c.A<y) (he:c.R y=0) : slope c y<0:=by
  rcases lt_or_ge c.A 1 with ha|ha
  swap;exact far h.toNarrow ha hy.le
  rcases le_total (U₁ c) 0 with hh|hh
  · exact convex h.toNarrow hh hy he
  obtain ⟨hb,hg⟩:=h.focal ha
  exact curved h.toSun hg hb hh hy

theorem Slim.bay (h:Slim c) (hp:Entry c) (hm:Exit c) : Good c:=by
  refine ⟨h.toSun,?_,h.away,h.toSun.rear⟩
  intro m he
  rw [←determinant]
  obtain ⟨hn,_,h₀,hz,_⟩ := station h.toSun ((evalu ..).trans he)
  rw [hz]
  rcases hn.lt_or_gt with hy|hy
  · have hv:m.2< -1 := lt_of_not_ge fun hh=>(hm _ hh hy).ne' h₀
    exact mul_pos (neg_pos.mpr hy) (inflow h.toNarrow hv h₀)
  apply mul_pos_of_neg_of_neg (neg_neg_of_pos hy)
  rcases lt_trichotomy m.2 c.A with hh|hh|hh
  · exact ((hp.1 _ hy hh).ne' h₀).elim
  · rw [hh] at h₀ ⊢
    exact hp.2 h₀
  exact h.outflow hh h₀

end Stream.Rill
end Chambers.Ascend.Dune

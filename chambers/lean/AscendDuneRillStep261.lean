import AscendDuneTentFire261
import AscendDunePondEnd261
import AscendDuneGullyEnd261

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

theorem force_up (c:Params) (t y:ℝ):(cool c t).R y=c.R y+t:=by
  unfold Params.R
  change c.q*(c.xNull y)^2+(1-c.A+y)*c.xNull y+c.C*y^2+c.e*y+(c.j+t)=_
  ring
theorem alpha_up (c:Params) (t:ℝ):(cool c t).α=c.α-t/(1+c.A):=by
  unfold Params.α
  rw [force_up]
  change -(c.R c.A+t)/(1+c.A)=_
  ring
theorem beta_up (c:Params) (t:ℝ):(cool c t).β=c.β+t/(1+c.A):=by
  unfold Params.β
  rw [force_up,add_div];rfl
theorem sum_up (c:Params) (t:ℝ):(cool c t).α+(cool c t).β=c.α+c.β:=by
  rw [alpha_up,beta_up];ring
theorem up (h:Trim c) (ht:0≤t):Trim (cool c t):=by
  refine ⟨⟨⟨h.pos,h.left,h.right,h.down,h.gap⟩,h.turn,?_,?_⟩,?_⟩
  · rw [alpha_up];exact (sub_le_self _ (div_nonneg ht (add_pos zero_lt_one h.pos).le)).trans h.trace
  · rw [sum_up];exact h.margin
  intro ha
  obtain ⟨hh,hg⟩:=h.focal ha
  exact ⟨hh,by unfold gauge;rw [sum_up];exact hg⟩
theorem ascent (h:Backing 2 false c m z) (hθ:0<c.θ) (ht:0≤t):
    Sound (cool c t) ∧ 0<(cool c t).R (cool c t).A:=by
  have hv:=up (trim h (by decide) hθ) ht
  have hu:0<c.R c.A:=neg_neg_iff_pos.mp (neg_of_div_neg_left (h.toGlass.alpha.1 h.signed) (add_pos zero_lt_one h.pos).le)
  have ha:0<(cool c t).R (cool c t).A:=by rw [force_up];exact add_pos_of_pos_of_nonneg hu ht
  have hE:Entry (cool c t):=by
    refine ⟨fun y hy hh=>?_,fun he=>(ha.ne' he).elim⟩
    rw [force_up]
    exact add_pos_of_pos_of_nonneg (lt_of_not_ge fun hn=>(fall h.pure hy hh hn).not_ge hu.le) ht
  have hneg:0<c.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.good.away
  have he:Exit (cool c t):=by
    intro y hy hl;rw [force_up]
    apply add_pos_of_pos_of_nonneg _ ht
    rcases hy.eq_or_lt with rfl|hh
    · exact hneg
    exact Dune.rise h.pure hl hh hneg.le
  have hg:=hv.bay hE he
  refine ⟨⟨hv.toCourse,hg,?_⟩,ha⟩
  rcases ht.eq_or_lt with rfl|ht
  · rw [cool_start];exact fun he=>(regular_iff _).mp h.live (.inr (.inr (.inr he)))
  intro he
  rcases hv.toSun.emits hg.pure he with he|u
  · apply h.toGlass.heats h.rises₂ _ he
    refine ⟨rfl,rfl,fun {y} _=>?_⟩
    dsimp [cool];linarith only [ht]
  exact Wing.impossible u.some hv.toSun.flip.range hv.toCourse.back

end Stream.Rill
end Chambers.Ascend.Dune

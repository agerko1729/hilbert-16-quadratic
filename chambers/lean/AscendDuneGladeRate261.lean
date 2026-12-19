import AscendDuneGladeRigid261
import AscendDuneRillLow261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/

/-! The derivative margin follows from StableStation.internal_rate. -/
open FourCycles.Saddle
theorem internal_gap {b:Positive.Profile} {g:Drive} (w:StraightRise p g) (h : Positive.Represents p b) (s : Flights p)
    (hp : Conditions p) (ht : t ∈ Ico 0 1) (hx : x ∈ Ioo 0 p.A)
    (he : (g.shift p t).R x = 0) : p.γ < Saddle.slope (g.shift p t) x := by
  let v := g.shift p t
  have hz : Saddle.W v x = 0 := by unfold Saddle.W v;rw [he,mul_zero,zero_div]
  obtain ⟨y,hy,hg⟩ := w.earlier h s ht.1 hx hz.le
  have hm : p.γ < Saddle.slope v x := by
    by_contra! hn
    let f := fun z => Saddle.W v z-p.γ*Saddle.height v z
    have hd (z : ℝ) (hj : z ∈ Icc y x) : HasDerivAt f
        ((Saddle.slope v z-p.γ)*heightD v z) z := by
      have hpos := hy.1.trans_le hj.1
      have hne := (hj.2.trans_lt hx.2).ne
      convert! (W_deriv_all v (w.range t) (by change p.q ≠ -1;linarith [w.q]) hpos hne).sub
        ((height_derivative v (w.range t) hpos).const_mul p.γ) using 1
      ring
    have hf : f y < f x := Excursion.rises hy.2
      (fun _ hj => (hd _ hj).continuousAt.continuousWithinAt) (by
        intro z hj
        have hu : Saddle.slope v z < p.γ := lt_of_not_ge (fun he =>
          hn.not_gt (upward (w.conditions hp ht) (hy.1.trans hj.1) hj.2 hx.2 le_rfl he))
        rw [(hd _ (Ioo_subset_Icc_self hj)).deriv]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hu) (heightD_left v (hy.1.trans hj.1) (hj.2.trans hx.2)))
    unfold f at hf
    rw [hz] at hf
    change Saddle.W (g.shift p t) y-p.γ*Saddle.height p y < 0-p.γ*Saddle.height p x at hf
    linarith only [hf,hg]
  exact hm

theorem root_identity (hp : p.saddleRange) (hq : 0 < p.q)
    (hx : x ∈ Ioo 0 p.A) (he : p.R x = 0)  :
    x^3*Confinement.slope p x= -Saddle.slope p x*((x-p.A)*(1+x))^2 := by
  have hv := S_deriv p hx.1
  have hd := Confinement.slope_deriv p hx.1.ne'
  have hu := hasDerivAt_id' x
  have hz : (x-p.A)*(1+x) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) (by linarith [hx.1])
  have hi := (hv.neg.mul hd).div ((hu.sub_const p.A).mul (hu.const_add 1)) hz.ne
  have hh := (W_deriv_all p hp (by linarith) hx.1 hx.2.ne).unique hi
  simp only [Pi.mul_apply,Pi.neg_apply,he,mul_zero,zero_add,zero_mul,sub_zero] at hh
  have hS:=S_pos p hx.1
  have hA:=hx.1
  have hl:0<1+x:=by positivity
  have hT: x-p.A≠0:=sub_ne_zero.mpr hx.2.ne
  unfold heightD at hh
  field_simp at hh
  linarith only [hh]

theorem strong_gap {b:Positive.Profile} (h:Rail p b) (hx:x∈Ioo 0 p.A) (he:p.R x=0):
    x^3*Confinement.slope p x≤ -p.γ*((x-p.A)*(1+x))^2:=by
  obtain ⟨v⟩:=h.flight
  have hg:=internal_gap (h.toCold.straight h.sink) h.repr v (Conditions.of_match h.repr h.sink v)
    (left_mem_Ico.mpr zero_lt_one) hx (by rwa [Drive.zero])
  rw [Drive.zero] at hg
  rw [root_identity h.toLargerSide.hp h.left hx he]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hg.le) (sq_nonneg _)

end Glade

end Chambers.Ascend.Dune

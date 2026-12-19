import SkiesBirchOffshore261
/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/

/-! Adaptation of the equal-force bound in AscendPositiveWeak261
for a possible equatorial flight. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open FourCycles FourCycles.Saddle
variable {l n : ℝ}
theorem weak_peak (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hz : p.α = 0) (ht : 0 < p.θ) (hb' : p.θ < p.β)
    (hr : p.f p.p ≤ p.θ/p.β) (hl:0<l) (hlA:l<p.A) (hAn:p.A<n) (he:Saddle.height p l=Saddle.height p n) (hW:Saddle.W p l=Saddle.W p n) :
    ∃ w : Shape p, 1 < w.c ∧ p.pStar < w.b ∧ w.b ≤ p.p ∧ p.f w.b = p.θ/p.β := by
  have hb := ht.trans hb'
  obtain ⟨w,hc,hw⟩ := Shape.exists_level hk (div_pos ht hb) ((div_lt_one hb).mpr hb')
  have hlo : w.b ≤ p.p := by
    by_contra! h
    have he : p.f w.b < p.f p.p := by
      unfold Params.f
      rw [div_lt_div_iff_of_pos_right hk]
      linarith only [mul_pos (sub_pos.mpr h)
        (show 0 < 1+p.k-w.b-p.p by linarith [w.kin,w.one])]
    rw [hw] at he
    exact hr.not_gt he
  refine ⟨w,hc,?_,hlo,hw⟩
  by_contra! hh
  have hn : 3*w.b ≤ 2*w.c := by
    unfold Params.pStar at hh
    unfold Shape.c
    linarith only [hh]

  have hs : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk)
  have hv := force_difference p hp (by linarith) hk hl hlA hAn he
  rw [hW,sub_self,hz,zero_mul,add_zero] at hv
  have heq := (mul_eq_zero.mp hv.symm).resolve_left hs.ne'
  have hd : Saddle.D p l n = p.f w.b := by
    rw [hw,eq_div_iff hb.ne']
    linarith only [heq]
  have hu : w.U l = w.U n := by
    unfold Shape.U
    linarith only [(div_eq_iff hs.ne').mp hd]
  obtain ⟨u,hu'⟩ := w.peak.pair_of_eq hl (hlA.trans hAn) hu
  have ha := w.small hp u hc hn hlo
  rw [Shape.Δ,hu',he,sub_self] at ha
  exact lt_irrefl _ ha
theorem rate_pos (h:Rest p) (hg:0≤grade p):p.f p.p≤p.θ/p.β:=by
  have hk:=h.k_pos
  have ha:=add_pos zero_lt_one h.pos
  have hv:p.k*(1+p.A)^2*p.f p.p=p.k-p.q*p.A:=by
    unfold Params.f Params.p
    field_simp
    unfold Params.k;ring
  rw [h.grade,score] at hg
  rw [le_div_iff₀ h.away]
  apply le_of_mul_le_mul_left _ (mul_pos hk (sq_pos_of_pos ha))
  linarith only [hg,congrArg (· *p.β) hv]
theorem Cool.missed (h:Cool p) (hg:0≤grade p) (he:Focused.strength p≤5):Bautin.Sky.Mismatch p:=by
  intro l n hl hlA hAn hv hw
  have hb:p.θ<p.β:=by
    rw [Saddle.height_eq p (by linarith only [h.left])] at hv
    have hf:F p l=F p n:=by linarith only [hv]
    rw [agrees h.range h.left h.pole hl hlA.ne,agrees h.range h.left h.pole (h.pos.trans hAn) hAn.ne',smoothF,smoothF,hf] at hw
    have ht:ChamberWeakBound.Match p l n:=⟨hl,hlA,hAn,hf,by linarith only [hw]⟩
    exact (lt_mul_of_one_lt_left h.angle (lt_add_of_pos_right _ ht.pos)).trans (ht.bits h.k_pos h.angle h.away).2
  obtain ⟨w,_,h₁,h₂,_⟩:=weak_peak h.range h.left h.k_pos h.pole h.angle hb (rate_pos h.toRest hg) hl hlA hAn hv hw
  exact he.not_gt ((large_A h.pos).mp (h₁.trans_le h₂))
theorem Cool.no_fire (h:Cool p) (hg:0≤grade p) (he:Focused.strength p≤5):¬Nonempty (Bautin.Sky.Flight p):=by
  rintro ⟨u⟩;exact u.impossible h.range h.angle.ne' (h.missed hg he)
theorem Cool.no_up (h:Cool p) (hg:0≤grade p) (he:Focused.strength p≤5)
    (u:Cross p (vertex p) x):False:=by
  obtain ⟨d⟩:=upper_twoArcs u.L h.pos h.bank.ne' (fun t=>Confinement.upper_orbit u.periodic u.surrounds u.zero h.pos ⟨t,rfl⟩)
  obtain ⟨l,n,hl,h₁,h₂,h₃,h₄⟩:=(d.paired h.range).matched.1
  exact h.missed hg he l n hl h₁ h₂ h₃ h₄
end Chambers.Skies.Median.Haven.Birch
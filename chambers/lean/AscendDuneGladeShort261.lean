import AscendDuneGladeBase261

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

open FourCycles.Saddle (S)
theorem BasePoint.focus (h:BasePoint p m) (ha:p.α=0):Focused p:=
  ⟨⟨h.range,h.left,h.toSun.k_pos,ha,h.angle,h.beta⟩,(h.joined ha).2.positive⟩
theorem score_high (h:Rest p) (ht:p.θ<0) (v:Saddle.Flights p)
    (hs:5≤Focused.strength p ∨ p.q≤1/3):0<Ascend.score p:=by
  obtain ⟨x,hx,he⟩:=v.common.equal_force
  obtain ⟨hl,hlA,hl'⟩:=v.left _ ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hAn,hn'⟩:=v.right _ ⟨hx.1,hx.2.le.trans (min_le_left _ _)⟩
  let l:=v.l x
  let n:=v.n x
  let w:One.Pair p l n:=⟨hl,hlA,hAn,hl'.trans hn'.symm⟩
  have hS:S p l<S p n:=Real.rpow_lt_rpow hl.le (hlA.trans hAn) h.k_pos
  have hF:=w.gap h.range h.left h.k_pos
  change Saddle.W p n=Saddle.W p l at he
  rw [he,sub_self] at hF
  have hG:=(mul_eq_zero.mp hF.symm).resolve_left (sub_pos.mpr hS).ne'
  unfold One.dividedGap at hG
  rw [h.pole,zero_mul,add_zero] at hG
  have hD:Saddle.D p l n<0:=neg_of_mul_neg_right (by linarith only [hG,ht]) h.away.le
  have ha:=h.pos
  have hk:=h.k_pos
  have hq:=h.left
  have hg:One.threshold p≤p.p:=by
    rcases hs with hs|hs
    · unfold One.threshold Params.p Params.k Focused.strength at *
      apply (le_div_iff₀ (add_pos zero_lt_one ha)).mpr;linarith only [hs]
    exact le_trans (by unfold One.threshold Params.k;linarith only [hs]) (One.low_station h.range hs w hD)
  have hL:=mul_lt_mul_of_pos_left (w.secant_bound h.range hk hD hg) h.away
  have h₀:One.level p=(p.q*p.A-p.k)/(p.k*(1+p.A)^2):=by
    unfold One.level Params.p;field_simp;unfold Params.k;ring
  rw [h₀,←mul_div_assoc,lt_div_iff₀ (by positivity)] at hL
  unfold Ascend.score
  linarith only [hL,congrArg (p.k*(1+p.A)^2*·) hG]

theorem BasePoint.short (h:BasePoint p m) (ha:p.α=0) (hx:Cross p m x) (hd:0≤deriv (Δ p m) x):
    Ascend.score p<0∧Focused.strength p<5∧1/3<p.q:=by
  let k:=(h.joined ha).2
  have hf:Chambers.Hopf.first (model p) (vertex p)<0:=lt_of_not_ge fun he=>((h.focus ha).falls he hx).not_ge hd
  have hs:Ascend.score p<0:=neg_of_mul_neg_right (k.first.symm.trans_lt
    (mul_neg_of_pos_of_neg (pow_pos k.freq_pos _) hf)) h.pos.le
  have hu:=score_high k h.angle (hx.flights h.range)
  exact ⟨hs,lt_of_not_ge fun he=>hs.not_ge (hu (.inl he)).le,lt_of_not_ge fun he=>hs.not_ge (hu (.inr he)).le⟩
end Glade

end Chambers.Ascend.Dune

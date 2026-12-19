import AscendDuneStream261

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

namespace Stream
open FourCycles.Saddle (S D J force_difference secant_bounds Shape matched)
def gauge (c:Params):=(c.k-c.q*c.A)*(c.α+c.β)-c.k*(1+c.A)^2*c.θ
theorem marked (h:Sun c) (ha:c.α≤0) (hb:0<c.β) (ht:0<c.θ) (hm:matched c)
    (hi:c.p≤c.pStar ∨ c.k≤2/3) : 0<c.k-c.q*c.A ∧ 0<gauge c:=by
  have hA:=h.pos
  have hk:=h.k_pos
  obtain ⟨l,n,hl,hlA,hAn,hh,hw⟩ := hm.1
  have hln:=hlA.trans hAn
  have hs : 0 < S c n-S c l := sub_pos.mpr (Real.rpow_lt_rpow hl.le hln hk)
  have hg := force_difference c h.range (by linarith only [h.left]) hk hl hlA hAn hh
  rw [hw,sub_self] at hg
  have hg' := (mul_eq_zero.mp hg.symm).resolve_left hs.ne'
  have hu := secant_bounds h.range hk hl hlA hAn
  have hT := (one_div_pos.mpr (sub_pos.mpr hAn)).trans hu.2.2
  have hd : 0<Saddle.D c l n :=pos_of_mul_pos_right (a:=c.β)
    (by linarith only [hg',ht,mul_nonpos_of_nonpos_of_nonneg ha hT.le]) hb.le
  have hd' : Saddle.D c l n < 1 := hu.1.trans ((div_lt_one (by linarith)).mpr (by linarith))
  have hc : c.θ≤(c.α+c.β)*Saddle.D c l n:=by
    linarith only [hg',mul_le_mul_of_nonpos_left (hu.1.trans (hu.2.1.trans hu.2.2)).le ha]
  have hpos:=pos_of_mul_pos_left (ht.trans_le hc) hd.le
  obtain ⟨v,hv,he'⟩ := Shape.exists_level hk hd hd'
  have hU : v.U l = v.U n := by
    unfold Shape.U
    rw [he']
    have h := div_mul_cancel₀ (J c n-J c l) hs.ne'
    change Saddle.D c l n*(S c n-S c l) = _ at h
    linarith only [h]

  have hn:c.p<v.b:=by
    by_contra! hn
    have hd : v.b ≤ c.pStar := by
      rcases hi with hi|hi
      · exact hn.trans hi
      unfold Params.pStar;linarith only [v.kin,hi]
    have hσ : 3*v.b ≤ 2*v.c := by unfold Params.pStar at hd;unfold Shape.c;linarith
    obtain ⟨a,hp'⟩ := v.peak.pair_of_eq hl hln hU
    have hf := v.small h.range a hv hσ hn
    rw [Shape.Δ,hp',hh,sub_self] at hf
    exact lt_irrefl _ hf
  have h₁:c.f v.b<c.f c.p:=by
    unfold Params.f
    rw [div_lt_div_iff_of_pos_right hk]
    linarith only [mul_pos (sub_pos.mpr hn) (show 0 < 1+c.k-v.b-c.p by linarith [v.kin,v.one])]
  rw [he'] at h₁
  have hv:c.f c.p*(c.k*(1+c.A)^2)=c.k-c.q*c.A:=by
    unfold Params.f Params.p;field_simp;unfold Params.k;ring
  have hh':0<c.k*(1+c.A)^2:=by positivity
  refine ⟨hv ▸ mul_pos (hd.trans h₁) hh',?_⟩
  unfold gauge
  rw [←hv]
  linarith only [mul_lt_mul_of_pos_right (hc.trans_lt (mul_lt_mul_of_pos_left h₁ hpos)) hh']
theorem short (h:Backing n false c m z) (hn:n≠0) (ht:0<c.θ) (hs:c.A≤1) :
    0<c.k-c.q*c.A ∧ 0<gauge c:=by
  apply marked h.toSun (h.toGlass.alpha.1 h.signed).le h.good.away ht
    ((Saddle.regular_nest h.toSun.range h.up).matched (h.toGlass.mark hn))
  rcases le_total c.k (2/3) with hk|hk
  · exact .inr hk
  left
  have hb:c.p≤1/2:=(div_le_iff₀ (add_pos zero_lt_one h.pos)).mpr (by linarith only [hs])
  unfold Params.pStar;linarith
end Stream

end Chambers.Ascend.Dune

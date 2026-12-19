import AscendDuneDirectionBounds261
import AscendFullStack261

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

theorem box (hp:LargerSide c) (hb:0≤c.β) (ht:0<c.field.trace m) (h:Cross c m x)
    (hx:0≤deriv (Δ c m) x):∃b,FullBox c b ∧ (1/3<c.q ∨ lo c<0) :=by
  obtain ⟨G,P,r,hG,hv,hP,hd⟩ := middle h hx
  have hm:m∈c.field.marks:=⟨_,strong_orbit hP.periodic h.zero (horiz c) ht.ne' hv⟩
  have ha:c.α<0:=by
    rcases Params.sign_of_upper_mark hp.hp h.pos hm with ⟨he,_⟩|⟨he,_⟩|⟨_,ha⟩
    · exact (ht.not_gt he).elim
    · exact (ht.ne' he).elim
    exact ha
  have hk : 0<c.k := sub_pos.mpr hp.right
  obtain ⟨b,hb⟩ := ChamberInputs.larger_represents hp.pos hp.left hk hp.theta hb
    ((Saddle.regular_nest hp.hp h.pos).matched hm)
  have hs := mul_neg_of_pos_of_neg (show 0<1+c.A by linarith [hp.pos]) ha
  rw [hb.shift_eq] at hs
  have hu := pos_of_mul_neg_right (neg_of_mul_neg_left hs (add_pos hp.pos b.S_pos).le)
    (neg_nonpos.mpr b.u_pos.le)
  obtain ⟨hS,_,hv⟩ := ChamberInputs.positive_source_domain hp.hp hb hu hG hP hd
  have hr : c.A≤b.ρ := by unfold Positive.Profile.d at hu;rw [hb.A] at hu;linarith
  rw [One.cutoff_eq hb] at hS
  rcases hv with hv|hv
  · exact ⟨b,⟨hb,hr,hS.le,.inl (Box.of_domain hb hu hv)⟩,.inl hv.q⟩
  obtain ⟨hh,hg⟩:=hv.2.2
  refine ⟨b,⟨hb,hr,hS.le,.inr ⟨hv.1,hh.le,hg.le⟩⟩,.inr ?_⟩
  unfold lo
  linarith only [(lt_div_iff₀ (add_pos zero_lt_one hp.left)).mp hh]

theorem front (hp:LargerSide c) (hb:0≤c.β) (ht:0<c.field.trace m) (hq:c.q≤1/3) (hl:0≤lo c) :
    Hard c m:=by
  intro x hx he
  obtain ⟨_,_,hd|hd⟩:=box hp hb ht hx he.ge
  · exact hq.not_gt hd
  exact hl.not_gt hd
theorem distant (hp:LargerSide c) (hb:0≤c.β) (ht:0<c.field.trace m) (hl:hi c≤0) :
    Hard c m:=by
  intro x hx he
  obtain ⟨_,hd,_⟩:=box hp hb ht hx he.ge
  have hk:=hd.right_bound
  unfold hi Params.k at hl;linarith only [hl,hk]

theorem weak_miss (h:Sun c) (ht:c.θ≤0) (ha:c.α=0) (hb:0<c.β) (hw:Balance.Stable c false) : Mismatch c:=by
  intro l r hl hu hv hh hg
  have hm:=hu.trans hv
  have hr:=hl.trans hm
  have hq:=h.left
  have he:=Saddle.force_difference c h.range (by linarith only [hq]) h.k_pos hl hu hv hh
  rw [hg,sub_self,ha,zero_mul,add_zero] at he
  have hs:0<Saddle.S c r-Saddle.S c l :=sub_pos.mpr (Real.rpow_lt_rpow hl.le hm h.k_pos)
  have hv:= (mul_eq_zero.mp he.symm).resolve_left hs.ne'
  have hD:Saddle.D c l r≤0:=nonpos_of_mul_nonpos_right (a:=c.β) (by linarith only [hv,ht]) hb
  have hj:Saddle.J c r≤Saddle.J c l:=by
    unfold Saddle.D at hD
    rw [div_le_iff₀ hs] at hD
    linarith only [hD]
  have hf:FourCycles.Saddle.F c l=FourCycles.Saddle.F c r:=by
    rw [FourCycles.Saddle.height_eq c (by linarith only [hq])] at hh
    linarith only [hh]
  have hle:Balance.tilt c l≤Balance.tilt c r:=by
    unfold Balance.tilt;rw [hf]
    have hp:=Balance.valid h
    have hr:0<Saddle.J c r:=div_pos (Saddle.S_pos c hr) (add_pos zero_lt_one hr)
    gcongr
  have hh:=Balance.strict h hw hl hm
  change (-1)*Balance.tilt c l<(-1)*Balance.tilt c r at hh
  linarith only [hh,hle]
end Channel

end Chambers.Ascend.Dune

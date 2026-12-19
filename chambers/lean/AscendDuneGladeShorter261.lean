import AscendDuneGladeSummit261
import AscendDuneChannel261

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
open Dune.Stream (lo)
theorem shorter (hp:LargerSide c) (hb:0≤c.β) (ht:0<c.field.trace m) (h:Cross c m x)
    (hx:0≤deriv (Δ c m) x):Focused.strength c<5 ∨ lo c<0 :=by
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

  · left
    have hR:=hv.radius
    have hq := hp.left
    have h₁ : 0<1+2*c.q := by positivity
    have hv : FourCycles.One.largeRadius c=(4-2*c.q)/(1+2*c.q) := by
      change 2*(1+2*((1-c.q)/c.q))/(3+(1-c.q)/c.q)=_
      rw [show 3+(1-c.q)/c.q=(1+2*c.q)/c.q by field_simp;ring]
      field_simp
      ring
  
    rw [hv,lt_div_iff₀ h₁] at hR
    unfold Focused.strength
    linarith only [hR]
  right
  unfold lo
  linarith only [(lt_div_iff₀ (add_pos zero_lt_one hp.left)).mp hv.2.2.1]

end Glade

end Chambers.Ascend.Dune

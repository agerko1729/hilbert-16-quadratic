import AscendDunePitchSplice261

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

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Pitch
open Dune.Course (integral)
variable {L R σ:ℝ} {V:ℝ→ℝ}

namespace Port
variable (h:Port p V σ)
include h
local notation "A₀" => stop p σ
local notation "φ" => I p V σ (pole p)
local notation "χ" => I p V σ (ramp p σ)

omit h in
def Outside (L R:ℝ):= (Ioo L R)ᶜ
theorem tail {y:ℝ} (hu:L≤A₀) (hr:p.A<R) (ht:y∈Outside L R):y≤A₀∨p.A<y:=by
  by_cases hy:y≤L
  · exact .inl (hy.trans hu)
  exact .inr (hr.trans_le (le_of_not_gt (fun hR=>ht ⟨lt_of_not_ge hy,hR⟩)))
theorem tail_bound (hl:0<L) (hu:L≤A₀) (hr:p.A<R):
    ∃B,∀y∈Outside L R,0<y→|pole p y/y|+|pressure p σ y|≤B:=by
  have hv:=hu.trans_lt h.wide.2
  let t:=min (p.A-L) (R-p.A)
  have ht:0<t:=lt_min (sub_pos.mpr hv) (sub_pos.mpr hr)
  let b:=1+|p.A|/t
  refine ⟨b+(|σ|+|2*p.q-1| *b+b^2),fun y hy hp=>?_⟩
  have hB:t≤|p.A-y|:=by
    rcases le_or_gt y L with ha|ha
    · exact (min_le_left _ _).trans ((sub_le_sub_left ha _).trans (le_abs_self _))
    have hu:R≤y:=le_of_not_gt (fun hu=>hy ⟨ha,hu⟩)
    rw [abs_sub_comm];exact (min_le_right _ _).trans ((sub_le_sub_right hu _).trans (le_abs_self _))
  have hN:p.A-y≠0:=abs_pos.mp (ht.trans_le hB)
  let x:=y/(p.A-y)
  have hh:|x|≤b:=by
    rw [show x=p.A/(p.A-y)-1 by unfold x;field_simp;ring]
    have he:=abs_sub (p.A/(p.A-y)) 1
    rw [abs_div,abs_one] at he
    exact he.trans (by unfold b;linarith only [div_le_div_of_nonneg_left (abs_nonneg p.A) ht hB])
  have ha:|pole p y/y|≤b:=by
    rw [show pole p y/y=x by unfold pole x;field_simp];exact hh
  apply add_le_add ha
  change |σ-(2*p.q-1)*x+x^2|≤_
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · rw [abs_mul];exact add_le_add_right (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) _
  rw [abs_pow];gcongr
end Port

structure Cord (p:Params) (V:ℝ→ℝ) (σ:ℝ) where
  U:ℝ→ℝ
  rate:ℝ→ℝ
  derivative:∀y,0<y→HasDerivAt U (B p V y*U y+y*(1+y)/V y-σ+rate y) y
  lower:∃a>0,∀y,0<y→a≤rate y
  upper:∃b,∀y,0<y→|U y/y|+|rate y|≤b
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune

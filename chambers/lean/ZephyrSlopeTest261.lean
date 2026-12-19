import ZephyrSlopePressure261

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
namespace Zephyr.Slope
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
variable {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
open Arch.Arc
open Motion (col Q)
open Joint (loc)
open Dune.Course (integral)
variable {L R:ℝ} {σ:Plane} {V:ℝ→ℝ}

namespace Port
variable (h:Port p V σ)
include h
local notation "φ" => I p V σ (pole p)
theorem avoid (hy:0<y) (ha:y<p.A) (hr:p.A<R) (hh:σ.1+δ p y<0):φ R<φ y:=by
  have he:=ha.trans hr
  have hd (t:ℝ) (ht:t∈Icc y R):0<deriv (K p V σ) t:=by
    have hp:=hy.trans_le ht.1
    rw [(h.KD hp).deriv,H]
    have hu:σ.1+δ p t<0:=lt_of_not_ge fun ht'=>hh.not_ge (h.back hy ht.1 ht')
    exact div_pos (sub_pos.mpr (hu.trans (div_pos (by positivity) (h.pos _ hp)))) (h.Wp t)
  have hv:K p V σ y<K p V σ R:=strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ ht=>(h.KD (hy.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun _ ht=>hd _ (interior_subset ht)) ⟨le_rfl,he.le⟩ ⟨he.le,le_rfl⟩ he
  have h₁:0<pole p y:=div_pos (sq_pos_of_pos hy) (sub_pos.mpr ha)
  have h₂:pole p R<0:=div_neg_of_pos_of_neg (sq_pos_of_pos (hy.trans he)) (sub_neg.mpr hr)
  unfold I
  linarith only [hv,div_pos h₁ (h.Wp y),div_neg_of_neg_of_pos h₂ (h.Wp R)]
theorem climb (hy:0<x) (hu:x<y) (he:(y<p.A ∧ 0≤σ.1+δ p y)∨p.A<x):φ x<φ y:=by
  have hd {z:ℝ} (hz:z∈Icc x y):0<deriv φ z:=by
    have ha:0<z:=hy.trans_le hz.1
    have hb:z<p.A∨p.A<z:=he.imp (fun h=>hz.2.trans_lt h.1) (fun h=>h.trans_le hz.1)
    have hv:z≠p.A:=hb.elim (fun he=>he.ne) (fun he=>he.ne')
    rw [(h.pole_D ha hv).deriv]
    exact div_pos (he.elim (fun hh=>(h.back ha hz.2 hh.2).trans_lt (h.up ha (hz.2.trans_lt hh.1))) (fun hh=>h.strict ha (.inr (hh.trans_le hz.1)))) (h.Wp _)
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hh=>(differentiableAt_of_deriv_ne_zero (hd hh).ne').continuousAt.continuousWithinAt)
    (fun _ hh=>hd (interior_subset hh)) ⟨le_rfl,hu.le⟩ ⟨hu.le,le_rfl⟩ hu

theorem thrust (hl:0<L) (hr:p.A<R) (he:φ R≤φ L) (hy:y∈Ioo L R):
    0<force p y (M p V σ (fun _=>φ R) y):=by
  have hv:=hl.trans hy.1
  rcases lt_trichotomy y p.A with ha|rfl|ha
  · have hh:φ R<φ y:=(le_or_gt 0 (σ.1+δ p y)).elim (fun h' =>he.trans_lt (h.climb hl hy.1 (.inl ⟨ha,h'⟩))) (h.avoid hv ha hr)
    rw [h.contrast hv ha.ne,h.sub]
    exact mul_pos_of_neg_of_neg (h.left_sign hv ha) (mul_neg_of_pos_of_neg (h.Wp _) (sub_neg.mpr hh))
  · simp [force,Params.h];positivity
  rw [h.contrast hv ha.ne',h.sub]
  exact mul_pos (h.right_sign ha) (mul_pos (h.Wp _) (sub_pos.mpr (h.climb hv hy.2 (.inr ha))))
end Port


end Zephyr.Slope
end Chambers.Ascend.Dune

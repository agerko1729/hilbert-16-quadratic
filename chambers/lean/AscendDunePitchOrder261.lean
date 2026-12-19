import AscendDunePitchAxis261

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

theorem climb (hy:0<x) (hu:x<y) (he:y≤A₀∨p.A<x):φ x<φ y:=by
  have hd {z:ℝ} (hz:z∈Icc x y):0<deriv φ z:=by
    have ha:0<z:=hy.trans_le hz.1
    have hb:z≤A₀∨p.A<z:=he.imp (fun h=>hz.2.trans h) (fun h=>h.trans_le hz.1)
    have hv:z≠p.A:=hb.elim (fun he=>(he.trans_lt h.wide.2).ne) (fun he=>he.ne')
    rw [(h.pole_D ha hv).deriv]
    exact div_pos (h.strict ha hb) (h.Wp _)
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hh=>(differentiableAt_of_deriv_ne_zero (hd hh).ne').continuousAt.continuousWithinAt)
    (fun _ hh=>hd (interior_subset hh)) ⟨le_rfl,hu.le⟩ ⟨hu.le,le_rfl⟩ hu

theorem descends (hu:A₀≤x) (he:x≤y):χ y≤χ x:=by
  have hp:=h.side.left
  have hs:=h.aim
  have hc {z:ℝ} (hz:z∈Icc x y):0<z:=(h.wide.1.trans_le hu).trans_le hz.1
  have hd {z:ℝ} (hz:z∈Icc x y):deriv χ z≤0:=by
    have ha:=hc hz
    have hv:=h.pos _ ha
    have hw:=h.Wp z
    rw [(h.ramp_D ha).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hu.trans hz.1))
  exact antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun _ hh=>(h.ramp_D (hc hh)).continuousAt.continuousWithinAt)
    (fun _ hh=>(h.ramp_D (hc (interior_subset hh))).differentiableAt.differentiableWithinAt)
    (fun _ hh=>hd (interior_subset hh)) ⟨le_rfl,he⟩ ⟨he,le_rfl⟩ he

theorem exit (ha:p.A<y):φ y<χ y:=by
  have hp:=h.side.left
  have hs:=h.aim
  have hv:=h.side.pos.trans ha
  have he:pole p y<0:=div_neg_of_pos_of_neg (sq_pos_of_pos hv) (sub_neg.mpr ha)
  have hR:0<ramp p σ y:=by unfold ramp;positivity
  exact sub_lt_sub_right ((div_lt_div_iff_of_pos_right (h.Wp y)).mpr (he.trans hR)) _
theorem middle (ha:y<p.A) (hr:A₀≤y):χ y≤φ y:=by
  have hp:=h.side.left
  have hs:=h.aim
  have hy:=h.wide.1.trans_le hr
  have hd:0≤force p y (ramp p σ y):=by
    rw [h.angle hy];exact mul_nonneg (by positivity) (sub_nonneg.mpr hr)
  rw [h.contrast hy ha.ne] at hd
  have hv:=sub_nonpos.mp (nonpos_of_mul_nonneg_right hd (h.left_sign hy ha))
  exact sub_le_sub_right ((div_le_div_iff_of_pos_right (h.Wp y)).mpr hv) _
theorem thrust (hl:0<L) (hr:p.A<R) (he:φ R≤φ L) (hy:y∈Ioo L R):
    0<force p y (M p V σ (fun _=>φ R) y):=by
  have hv:=hl.trans hy.1
  rcases lt_trichotomy y p.A with ha|rfl|ha
  · have hh:φ R<φ y:=by
      rcases le_total y A₀ with hw|hw
      · exact he.trans_lt (h.climb hl hy.1 (.inl hw))
      exact (h.exit hr).trans_le ((h.descends hw hy.2.le).trans (h.middle ha hw))
    rw [h.contrast hv ha.ne,h.sub]
    exact mul_pos_of_neg_of_neg (h.left_sign hv ha) (mul_neg_of_pos_of_neg (h.Wp _) (sub_neg.mpr hh))
  · simp [force,Params.h];positivity
  rw [h.contrast hv ha.ne',h.sub]
  exact mul_pos (h.right_sign ha) (mul_pos (h.Wp _) (sub_pos.mpr (h.climb hv hy.2 (.inr ha))))
end Port
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune

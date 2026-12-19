import AscendDunePitchSpan261
import AscendDunePitchCharge261
import AscendDunePitchOrder261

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

open Joint (Maps)
open FourCycles.Variation (restored dilated dilated_rate_general)
variable {J:Maps} {D:Point→ℝ} {β:Point} {U:ℝ→ℝ} {u:Flight p}

theorem raw_estimate (h:Joint.Regular J p D β) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:κ p<0) (hs:col D (forceDir p σ) β=0)
    (hu:Port p V σ) (hl:0<L) (hr:p.A<R)
    (hc:∀t∈Icc 0 (J.time β),(J.run β t).2∈Ioo L R ∧ (p.field.eval (J.run β t)).2<V (J.run β t).2):
    I p V σ (pole p) L<I p V σ (pole p) R:=by
  by_contra! hn
  let g:=fun _ : ℝ=>I p V σ (pole p) R
  let U:=M p V σ g
  have hT:∀t∈Icc 0 (J.time β),DifferentiableAt ℝ U (J.run β t).2 ∧ cost p σ U (J.run β t)<0:=by
    intro t ht
    let z:=J.run β t
    let y:=z.2
    obtain ⟨hy,hQ⟩:=hc _ ht
    have hv:0<y:=hl.trans hy.1
    have hP:=hu.pos _ hv
    have hF:0<force p y (U y):=hu.thrust hl hr hn hy
    have hd:HasDerivAt U (B p V y*U y+y*(1+y)/V y-σ+W p V y*0) y:=hu.MD hv (hasDerivAt_const ..)
    refine ⟨hd.differentiableAt,?_⟩
    have hh:cost p σ U z=force p y (U y)*((p.field.eval z).2-V y)/V y:=by
      unfold cost
      change (σ+deriv U y-(1+2*p.q)*U y/y)*(p.field.eval z).2 - force p y (U y)=_
      rw [hd.deriv]
      unfold B force;field_simp;ring
    exact hh.trans_lt (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hF (sub_neg.mpr hQ)) hP)
  exact (pressure_neg h hu.side hb hz he hk hT).ne hs

theorem estimate (u:Flight p) (h:Joint.Regular J p D β) (w:LargerSide p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:κ p<0) (hv:0<σ) (hs:col D (forceDir p σ) β=0):
    ∃L R,0<L ∧ L≤stop p σ ∧ p.A<R ∧ I p (rate u) σ (pole p) L < I p (rate u) σ (pole p) R:=by
  have hr:Port p (rate u) σ:=⟨w,fun _=>rate_cont u,fun _=>rate_pos u,hv⟩
  let f:=fun t:ℝ=>(J.run β t).2
  have hf:ContinuousOn f (Icc 0 (J.time β)):=fun _ ht=>(h.solution ht).continuousAt.snd.continuousWithinAt
  obtain ⟨l,hl,hL⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.period_pos.le) hf
  obtain ⟨r,_,hR⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.period_pos.le) hf
  let L:=min (f l/2) (stop p σ)
  let R:=max (f r) p.A+1
  have hp:0<f l:=h.upper _ hl
  have hL':0<L:=lt_min (half_pos hp) hr.wide.1
  have hR':p.A<R:=(le_max_right (f r) p.A).trans_lt (lt_add_one _)
  refine ⟨L,R,hL',min_le_right ..,hR',raw_estimate h hb hz he hk hs hr hL' hR' ?_⟩
  intro t ht
  exact ⟨⟨((min_le_left _ _).trans_lt (half_lt_self hp)).trans_le (hL ht),
    ((hR ht).trans (le_max_left _ _)).trans_lt (lt_add_one _)⟩,shadows u h hb hz t ht⟩
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune

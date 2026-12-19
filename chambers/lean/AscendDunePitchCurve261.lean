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

variable {a b:ℝ}
def mass (a b t:ℝ):=t^2+(a+b)*t*(1-t)+(1-t)^2
def chord (a b t:ℝ):=(a*t*(1-t)+t^2)/mass a b t
def tangent (a b t:ℝ):=(a*(1-t)^2+2*t*(1-t)+b*t^2)/(mass a b t)^2
theorem mass_pos (ha:0<a) (hb:0<b) (ht:t∈Icc 0 1):0<mass a b t:=by
  have he:=ht.1
  have hu:=sub_nonneg.mpr ht.2
  rcases he.eq_or_lt with rfl|hh
  · simp [mass]
  unfold mass;positivity
theorem tangent_pos (ha:0<a) (hb:0<b) (ht:t∈Icc 0 1):0<tangent a b t:=by
  have hu:=sub_nonneg.mpr ht.2
  have hv:=mass_pos ha hb ht
  rcases ht.1.eq_or_lt with rfl|hh
  · simpa [tangent,mass] using ha
  unfold tangent;positivity
theorem chord_D (ha:0<a) (hb:0<b) (ht:t∈Icc 0 1):HasDerivAt (chord a b) (tangent a b t) t:=by
  have hd:=hasDerivAt_id' t
  have hr:=hd.const_sub 1
  have hm:=((hd.fun_pow 2).fun_add ((hd.const_mul (a+b)).fun_mul hr)).fun_add (hr.fun_pow 2)
  have he:=((hd.const_mul a).fun_mul hr).fun_add (hd.fun_pow 2)
  apply (he.fun_div hm (mass_pos ha hb ht).ne').congr_deriv
  unfold tangent mass;ring
theorem interpolate {a b:ℝ} (hl:L<R) (he:x<y) (ha:0<a) (hb:0<b):
    ∃f d:ℝ→ℝ,f L=x ∧ f R=y ∧ d L=a ∧ d R=b ∧
      ∀t∈Icc L R,HasDerivAt f (d t) t ∧ ContinuousAt d t ∧ 0<d t:=by
  have hA:=sub_pos.mpr hl
  have hB:=sub_pos.mpr he
  let A:=a*(R-L)/(y-x)
  let B:=b*(R-L)/(y-x)
  let T:=fun t:ℝ=>(t-L)/(R-L)
  let f:=fun t:ℝ=>x+(y-x)*chord A B (T t)
  let d:=fun t:ℝ=>(y-x)*tangent A B (T t)/(R-L)
  have h₁:0<A:=by unfold A;positivity
  have h₂:0<B:=by unfold B;positivity
  have h₃:T L=0:=by simp [T]
  have h₄:T R=1:=by simp [T,hA.ne']
  refine ⟨f,d,by simp [f,h₃,chord],by simp [f,h₄,chord,mass],?_,?_,fun t ht=>?_⟩
  · simp [d,h₃,tangent,mass,A];field_simp
  · simp [d,h₄,tangent,mass,B];field_simp
  have hv:T t∈Icc 0 1:=⟨div_nonneg (sub_nonneg.mpr ht.1) hA.le,(div_le_one hA).mpr (sub_le_sub_right ht.2 _)⟩
  have hd:HasDerivAt T (1/(R-L)) t:=((hasDerivAt_id' t).sub_const L).div_const (R-L)
  have hp:=tangent_pos h₁ h₂ hv
  refine ⟨?_,?_,by unfold d;positivity⟩
  · apply ((((chord_D h₁ h₂ hv).comp t hd).const_mul _).const_add _).congr_deriv
    unfold d;ring
  have hu:=hd.continuousAt
  have hz:=mass_pos h₁ h₂ hv
  have hC:ContinuousAt (fun t=>mass A B (T t)) t:=by unfold mass;fun_prop
  unfold d tangent;fun_prop (disch:=positivity)
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune

import AscendDunePitchEnd261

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
namespace Braid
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
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
open Arch.Arc
open Motion (col Q)
open Joint (loc)
open Dune.Course (integral)
variable {L R:ℝ} {σ:Plane} {V:ℝ→ℝ}

structure Port (p:Params) (V:ℝ→ℝ) (σ:Plane):Prop where
  side:Sun p
  small:p.q<1/2
  smooth:∀y,0<y→ContinuousAt V y
  pos:∀y,0<y→0<V y
  aim:0<σ.1
  rising:0≤σ.2

def B (p:Params) (V:ℝ→ℝ) (y:ℝ):=(1+2*p.q)/y+p.h y/V y
def W (p:Params) (V:ℝ→ℝ) (y:ℝ):=Real.exp (integral 1 (B p V) y)
def H (p:Params) (V:ℝ→ℝ) (σ:Plane) (y:ℝ):=(y*(1+y)/V y-(σ.1+σ.2*y))/W p V y
def K (p:Params) (V:ℝ→ℝ) (σ:Plane):=integral 1 (H p V σ)
def I (p:Params) (V:ℝ→ℝ) (σ:Plane) (f:ℝ→ℝ) (y:ℝ):=f y/W p V y-K p V σ y
def M (p:Params) (V:ℝ→ℝ) (σ:Plane) (f:ℝ→ℝ) (y:ℝ):=W p V y*(K p V σ y+f y)
def residual (p:Params) (V:ℝ→ℝ) (σ:Plane) (y z d:ℝ):=d-B p V y*z+(σ.1+σ.2*y)-y*(1+y)/V y
def pole (p:Params) (y:ℝ):=y^2/(p.A-y)
def stop (p:Params) (_σ:Plane):=p.A/2
def pressure (p:Params) (σ:Plane) (y:ℝ):=σ.1+σ.2*y-(2*p.q-1)*(y/(p.A-y))+(y/(p.A-y))^2
def force (p:Params) (y z:ℝ):=y*(1+y)+p.h y*z

theorem intD {f:ℝ→ℝ} (hy:0<y) (hf:∀y,0<y→ContinuousAt f y):
    HasDerivAt (integral 1 f) (f y) y:=by
  have hc:ContinuousOn f (Ioi 0):=fun x hx=>(hf _ hx).continuousWithinAt
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (hc.mono (fun x hx=>(lt_min zero_lt_one hy).trans_le hx.1)).intervalIntegrable
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc y hy
  · exact hf _ hy

namespace Port
variable (h:Port p V σ)
include h
theorem Bc (hy:0<y):ContinuousAt (B p V) y:=by
  have hh:=h.smooth _ hy
  have hp:=h.pos _ hy
  unfold B Params.h;fun_prop (disch:=positivity)
theorem Wp (y:ℝ):0<W p V y:=Real.exp_pos _
theorem WD (hy:0<y):HasDerivAt (W p V) (W p V y*B p V y) y:=(intD hy (fun _=>h.Bc)).exp
theorem Hc (hy:0<y):ContinuousAt (H p V σ) y:=by
  have hh:=h.smooth _ hy
  have hp:=h.pos _ hy
  have hw:=(h.WD hy).continuousAt
  have hv:=h.Wp y
  unfold H;fun_prop (disch:=positivity)
theorem KD (hy:0<y):HasDerivAt (K p V σ) (H p V σ y) y:=intD hy (fun _=>h.Hc)
theorem ID {f:ℝ→ℝ} (hy:0<y) (hd:HasDerivAt f s y):
    HasDerivAt (I p V σ f) (residual p V σ y (f y) s/W p V y) y:=by
  apply ((hd.fun_div (h.WD hy) (h.Wp _).ne').fun_sub (h.KD hy)).congr_deriv
  have hw:=h.Wp y
  unfold residual H;field_simp;ring
theorem MD {f:ℝ→ℝ} (hy:0<y) (hd:HasDerivAt f s y):
    HasDerivAt (M p V σ f) (B p V y*M p V σ f y+y*(1+y)/V y-(σ.1+σ.2*y)+W p V y*s) y:=by
  apply ((h.WD hy).fun_mul ((h.KD hy).fun_add hd)).congr_deriv
  have hw:=h.Wp y
  unfold M H;field_simp;ring
theorem sub (f g:ℝ→ℝ) (y:ℝ):M p V σ f y-g y=W p V y*(f y-I p V σ g y):=by
  have hw:=h.Wp y
  unfold M I;field_simp;ring
end Port

namespace Port
variable (h:Port p V σ)
include h
local notation "A₀" => stop p σ
local notation "φ" => I p V σ (pole p)
theorem wide:0<A₀ ∧ A₀<p.A:=⟨half_pos h.side.pos,half_lt_self h.side.pos⟩
theorem contrast {z:ℝ} (hy:0<y) (he:y≠p.A):force p y z=p.h y*(z-pole p y):=by
  have he:=sub_ne_zero.mpr he.symm
  unfold force pole Params.h
  field_simp;ring
theorem left_sign (hy:0<y) (ha:y<p.A):p.h y<0:=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (by linarith)) hy
theorem right_sign (ha:p.A<y):0<p.h y:=by
  have hy:=h.side.pos.trans ha
  have hu:=sub_pos.mpr ha
  unfold Params.h;positivity
theorem pole_D (hy:0<y) (he:y≠p.A):HasDerivAt φ (pressure p σ y/W p V y) y:=by
  have he:=sub_ne_zero.mpr he.symm
  have hd:=((hasDerivAt_id' y).fun_pow 2).fun_div ((hasDerivAt_id' y).const_sub p.A) he
  apply (h.ID (f:=pole p) hy hd).congr_deriv
  have hv:=h.pos _ hy
  have hw:=h.Wp y
  simp only [residual,pressure,B,Params.h,pole]
  field_simp;ring

theorem pressure_bound (hy:0<y) (he:y≠p.A):σ.1≤pressure p σ y:=by
  let x:=y/(p.A-y)
  change σ.1≤σ.1+σ.2*y-(2*p.q-1)*x+x^2
  have hk:=mul_nonneg h.rising hy.le
  rcases he.lt_or_gt with ha|ha
  · have hx:0<x:=div_pos hy (sub_pos.mpr ha)
    linarith only [hk,sq_nonneg x,mul_neg_of_neg_of_pos (show 2*p.q-1<0 by linarith only [h.small]) hx]
  have hx:x< -1:=(div_lt_iff_of_neg (sub_neg.mpr ha)).mpr (by linarith only [h.side.pos])
  linarith only [hk,mul_pos_of_neg_of_neg (show x<0 by linarith only [hx])
    (show x+1-2*p.q<0 by linarith only [hx,h.side.left])]
theorem strict (hy:0<y) (hh:y≤A₀∨p.A<y):0<pressure p σ y:=
  h.aim.trans_le (h.pressure_bound hy (hh.elim (fun he=>(he.trans_lt h.wide.2).ne) (fun he=>he.ne')))
theorem climb (hy:0<x) (hu:x<y) (he:y<p.A∨p.A<x):φ x<φ y:=by
  have hd {z:ℝ} (hz:z∈Icc x y):0<deriv φ z:=by
    have ha:0<z:=hy.trans_le hz.1
    have hb:z<p.A∨p.A<z:=he.imp (fun h=>hz.2.trans_lt h) (fun h=>h.trans_le hz.1)
    have hv:z≠p.A:=hb.elim (fun he=>he.ne) (fun he=>he.ne')
    rw [(h.pole_D ha hv).deriv]
    exact div_pos (h.aim.trans_le (h.pressure_bound ha hv)) (h.Wp _)
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hh=>(differentiableAt_of_deriv_ne_zero (hd hh).ne').continuousAt.continuousWithinAt)
    (fun _ hh=>hd (interior_subset hh)) ⟨le_rfl,hu.le⟩ ⟨hu.le,le_rfl⟩ hu

theorem thrust (hl:0<L) (hr:p.A<R) (he:φ R≤φ L) (hy:y∈Ioo L R):
    0<force p y (M p V σ (fun _=>φ R) y):=by
  have hv:=hl.trans hy.1
  rcases lt_trichotomy y p.A with ha|rfl|ha
  · have hh:φ R<φ y:=he.trans_lt (h.climb hl hy.1 (.inl ha))
    rw [h.contrast hv ha.ne,h.sub]
    exact mul_pos_of_neg_of_neg (h.left_sign hv ha) (mul_neg_of_pos_of_neg (h.Wp _) (sub_neg.mpr hh))
  · simp [force,Params.h];positivity
  rw [h.contrast hv ha.ne',h.sub]
  exact mul_pos (h.right_sign ha) (mul_pos (h.Wp _) (sub_pos.mpr (h.climb hv hy.2 (.inr ha))))
end Port

end Braid
end Chambers.Ascend.Dune

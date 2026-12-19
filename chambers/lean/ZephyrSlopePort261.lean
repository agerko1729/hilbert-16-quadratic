import AscendDuneBraidActive261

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

def δ (p:Params) (y:ℝ):=(2*p.q+(1+2*p.q)*y)/(1+y)^2
def cut (p:Params):=(1-2*p.q)/(2*p.q)
structure Port (p:Params) (V:ℝ→ℝ) (σ:Plane):Prop where
  side:Sun p
  small:p.q<1/2
  smooth:∀y,0<y→ContinuousAt V y
  pos:∀y,0<y→0<V y
  aim:0<σ.1+2*p.q
  flat:σ.2=0

def B (p:Params) (V:ℝ→ℝ) (y:ℝ):=(1+2*p.q)/y+p.h y/V y
def W (p:Params) (V:ℝ→ℝ) (y:ℝ):=Real.exp (integral 1 (B p V) y)
def H (p:Params) (V:ℝ→ℝ) (σ:Plane) (y:ℝ):=(y*(1+y)/V y-(σ.1+δ p y))/W p V y
def K (p:Params) (V:ℝ→ℝ) (σ:Plane):=integral 1 (H p V σ)
def I (p:Params) (V:ℝ→ℝ) (σ:Plane) (f:ℝ→ℝ) (y:ℝ):=f y/W p V y-K p V σ y
def M (p:Params) (V:ℝ→ℝ) (σ:Plane) (f:ℝ→ℝ) (y:ℝ):=W p V y*(K p V σ y+f y)
def residual (p:Params) (V:ℝ→ℝ) (σ:Plane) (y z d:ℝ):=d-B p V y*z+(σ.1+δ p y)-y*(1+y)/V y
def pole (p:Params) (y:ℝ):=y^2/(p.A-y)
def stop (p:Params) (_σ:Plane):=min (p.A/2) (cut p)
def pressure (p:Params) (σ:Plane) (y:ℝ):=σ.1+δ p y-(2*p.q-1)*(y/(p.A-y))+(y/(p.A-y))^2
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
  unfold H δ;fun_prop (disch:=positivity)
theorem KD (hy:0<y):HasDerivAt (K p V σ) (H p V σ y) y:=intD hy (fun _=>h.Hc)
theorem ID {f:ℝ→ℝ} (hy:0<y) (hd:HasDerivAt f s y):
    HasDerivAt (I p V σ f) (residual p V σ y (f y) s/W p V y) y:=by
  apply ((hd.fun_div (h.WD hy) (h.Wp _).ne').fun_sub (h.KD hy)).congr_deriv
  have hw:=h.Wp y
  unfold residual H;field_simp;ring
theorem MD {f:ℝ→ℝ} (hy:0<y) (hd:HasDerivAt f s y):
    HasDerivAt (M p V σ f) (B p V y*M p V σ f y+y*(1+y)/V y-(σ.1+δ p y)+W p V y*s) y:=by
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
theorem wide:0<A₀ ∧ A₀<p.A:=⟨lt_min (half_pos h.side.pos) (div_pos (by linarith only [h.small]) (by linarith only [h.side.left])),(min_le_left _ _).trans_lt (half_lt_self h.side.pos)⟩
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

end Port
end Zephyr.Slope
end Chambers.Ascend.Dune

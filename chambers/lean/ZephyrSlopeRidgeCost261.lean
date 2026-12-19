import ZephyrSlopeRidgeBar261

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

namespace Ridge
open Joint (Maps)
variable {J:Maps} {D:Point→ℝ} {β:Point} {z:ℝ} 
def ratio (p:Params) (z:ℝ):=z/(p.A+z)
def localCost (p:Params) (z:ℝ):=(1-2*p.q)*ratio p z
theorem cheap (w:Bar p z) (v:Plane) (hy:0<v.2) (he:v.1≤line p z v.2):
    Braid.cost p (localCost p z,0) (fun y=> -ratio p z*y) v<0:=by
  let K:=ratio p z
  have hk:0<K:=div_pos w.zpos (add_pos w.pos w.zpos)
  have hu:K*p.A=(1-K)*z:=by have ha:=w.pos;have hz:=w.zpos;unfold K ratio;field_simp;ring
  have hd:HasDerivAt (fun y=> -ratio p z*y) (-K) v.2:=by simpa using (hasDerivAt_id' v.2).const_mul (-K)
  have hQ:(p.field.eval v).2= v.1*v.2+g p:=by rw [Params.field_eval];rfl
  have ha:anchor p z*z=g p:=div_mul_cancel₀ _ w.zpos.ne'
  have hr:rate p z*z=p.A:=div_mul_cancel₀ _ w.zpos.ne'
  have hL:(p.field.eval v).2*z<p.A*(1+v.2)*(z+v.2):=by
    rw [hQ];unfold line at he
    have hh:=mul_le_mul_of_nonneg_right he (mul_pos hy w.zpos).le
    rw [show (anchor p z+rate p z*v.2)*(v.2*z)=g p*v.2+p.A*v.2^2 by linear_combination v.2*ha+v.2^2*hr] at hh
    linarith only [hh,mul_lt_mul_of_pos_right w.limits.2 (add_pos hy w.zpos),mul_pos (mul_pos w.pos hy) w.zpos]
  have hv:K*(p.field.eval v).2<(1-K)*(1+v.2)*(v.2+z):=by
    apply lt_of_mul_lt_mul_right _ w.zpos.le
    rw [show (1-K)*(1+v.2)*(v.2+z)*z=K*p.A*(1+v.2)*(z+v.2) by rw [hu];ring]
    linarith only [mul_lt_mul_of_pos_left hL hk]
  rw [Braid.cost,hd.deriv,Braid.force]
  have h₀:p.h v.2*v.2=(v.2-p.A)*(1+v.2):=by unfold Params.h;field_simp
  have h₁:(1+2*p.q)*(-ratio p z*v.2)/v.2= -(1+2*p.q)*K:=by unfold K;field_simp
  simp only [h₁,localCost,zero_mul,add_zero]
  unfold K at *
  linear_combination hv + ratio p z*h₀ - (1+v.2)*hu
end Ridge
end Zephyr.Slope
end Chambers.Ascend.Dune

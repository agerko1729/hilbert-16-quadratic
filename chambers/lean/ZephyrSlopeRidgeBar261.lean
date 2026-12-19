import ZephyrSlopeEnd261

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
def rate (p:Params) (z:ℝ):=p.A/z
def anchor (p:Params) (z:ℝ):=g p/z
def line (p:Params) (z y:ℝ):=anchor p z+rate p z*y
structure Bar (p:Params) (z:ℝ):Prop extends Peak p where
  small:p.q<1/3
  two:2<p.A
  minus:p.e<0
  zpos:0<z
  zone:z≤1
  value:p.R (-z)≤1/2
namespace Bar
variable (w:Bar p z)
include w
theorem low: -1/2<p.C:=by
  by_contra! hn
  have he:=w.gap
  have ht:=mul_le_mul_of_nonneg_left hn w.k_pos.le
  unfold Params.k at he ht
  linarith only [he,ht,w.small]
theorem limits:1<g p∧g p<p.A:=by
  have hq:=w.left
  have ha:=w.pos
  unfold Bautin.Sky.g
  constructor
  · rw [lt_div_iff₀ (by positivity)];linarith only [w.two,w.small]
  rw [div_lt_iff₀ (by positivity)];linarith only [mul_pos ha hq]
theorem price:2<rate p z:=by rw [rate,lt_div_iff₀ w.zpos];linarith only [w.two,w.zone]
theorem base_pos:0<anchor p z:=div_pos (zero_lt_one.trans w.limits.1) w.zpos
theorem top (hy:0<y):0<line p z y:=by
  unfold line
  exact add_pos w.base_pos (mul_pos (by linarith only [w.price]) hy)
theorem start:p.j+(1-p.A)*anchor p z+p.q*(anchor p z)^2-rate p z*g p<0:=by
  have he:p.xNull (-z)=anchor p z:=by
    rw [Params.xNull_eq]
    unfold anchor Bautin.Sky.g Params.t;ring
  have hw:=w.value
  simp only [Params.R,he] at hw
  have hg:anchor p z*z=g p:=div_mul_cancel₀ _ w.zpos.ne'
  have hj:0<g p:=zero_lt_one.trans w.limits.1
  have hu:z^2≤1:=by nlinarith only [w.zone,w.zpos]
  linarith only [hw,hg,w.limits.1,mul_lt_mul_of_pos_right w.price hj,mul_neg_of_neg_of_pos w.minus w.zpos,
    mul_lt_mul_of_pos_right w.low (sq_pos_of_pos w.zpos),hu]
theorem cross (hy:0<y):(p.field.eval (line p z y,y)).1-rate p z*(p.field.eval (line p z y,y)).2<0:=by
  let a:=rate p z
  let b:=anchor p z
  have ha:0<a:=by linarith only [w.price]
  have hq:2*p.q<1:=by linarith only [w.small]
  have ht:1<(1-p.q)*a:=by linarith only [w.price,hq,mul_pos ha (sub_pos.mpr hq)]
  have hh:p.C+a-(1-p.q)*a^2<0:=by linarith only [w.down,mul_lt_mul_of_pos_right ht ha]
  have hz:b<a:=div_lt_div_of_pos_right w.limits.2 w.zpos
  have hL:(1-p.A)*a+p.e+b+(2*p.q-1)*a*b<0:=by
    linarith only [mul_lt_mul_of_pos_right w.two ha,w.minus,hz,mul_neg_of_neg_of_pos (sub_neg.mpr hq) (mul_pos ha w.base_pos)]
  have h₀:=w.start
  rw [Params.field_eval]
  simp only [line,Bautin.Sky.g,Params.t,div_eq_mul_inv] at h₀ ⊢
  dsimp only [a,b] at hh hL
  linarith only [h₀,mul_neg_of_neg_of_pos hh (sq_pos_of_pos hy),mul_neg_of_neg_of_pos hL hy]
end Bar
end Ridge
end Zephyr.Slope
end Chambers.Ascend.Dune

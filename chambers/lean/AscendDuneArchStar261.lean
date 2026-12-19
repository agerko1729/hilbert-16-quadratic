import AscendDuneArchShallow261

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
local notation "idx" => FourCycles.One.index
def star (p:Params) (x:ℝ):=p.k*(1+x)^2*(-p.θ)/(p.q*x-p.k)
def poleD (p:Params) (x:ℝ):=p.k*(-p.θ)*(1+x)*(p.q*x-p.q-2*p.k)/(p.q*x-p.k)^2
def jump (p:Params) (x:ℝ):=p.k*(-p.θ)*((1+2*p.q)*x+2*p.q-4)/(p.q*x-p.k)^2
theorem radius (h:Sun p):largeRadius p=(4-2*p.q)/(1+2*p.q):=by
  have hq:=h.left
  have hk:=h.k_pos
  unfold largeRadius FourCycles.One.index
  field_simp
  unfold Params.k;ring
theorem hierarchy (h:Sun p) (hq:1/3<p.q):idx p < largeRadius p ∧ largeRadius p<port p:=by
  rw [radius h,FourCycles.One.index,port,div_lt_div_iff₀ h.left h.bank,
    div_lt_div_iff₀ h.bank h.k_pos]
  unfold Params.k;constructor <;> linarith only [hq]
theorem tail (h:Sun p) (ha:idx p < a):0<p.q*a-p.k:=by
  linarith only [(div_lt_iff₀ h.left).mp ha]
theorem star_pos (h:Sun p) (ht:p.θ<0) (ha:idx p < a):0<star p a:=by
  have hm:0<a:=(div_pos h.k_pos h.left).trans ha
  exact div_pos (mul_pos (mul_pos h.k_pos (sq_pos_of_pos (add_pos zero_lt_one hm))) (neg_pos.mpr ht)) (tail h ha)
theorem score_star (h:Sun c) (ha:idx c < c.A):
    Ascend.score c=(c.q*c.A-c.k)*(c.β-star c c.A):=by
  unfold Ascend.score star;have he:=tail h ha;field_simp;ring
theorem jump_pos (h:Sun p) (ht:p.θ<0) (ha:idx p < a) (hr:largeRadius p<a):0<jump p a:=by
  rw [radius h,div_lt_iff₀ h.bank] at hr
  exact div_pos (mul_pos (mul_pos h.k_pos (neg_pos.mpr ht)) (by linarith only [hr])) (sq_pos_of_pos (tail h ha))
theorem starD (h:Sun p) (ha:idx p < a):HasDerivAt (star p) (poleD p a) a:=by
  have he:=tail h ha
  let v:=hasDerivAt_id' a
  apply (((((v.const_add 1).fun_pow 2).const_mul p.k).mul_const (-p.θ)).fun_div
    ((v.const_mul p.q).sub_const p.k) he.ne').congr_deriv
  unfold poleD;ring
theorem impulse (h:Sun p) (ha:idx p < a):
    poleD p a*(room p a/(1+a))=p.k*(p.θ-star p a)/a+jump p a:=by
  have he:=tail h ha
  have hv:0<a:=(div_pos h.k_pos h.left).trans ha
  unfold poleD room star jump
  have hf:a*p.q-p.k≠0:=by linarith only [he]
  field_simp
  unfold Params.k;ring
def locus (p:Params) (x:ℝ):=point p x (star p x)
theorem locus_score (h:Sun p) (ha:idx p < a):Ascend.score (locus p a)=0:=by
  have hp:0<a:=(div_pos h.k_pos h.left).trans ha
  have hu:Sun (locus p a):=sun h hp
  rw [score_star hu ha,show (locus p a).β=star p a from (zeros h hp).2]
  exact mul_eq_zero_of_right _ (sub_self _)
theorem locus_start (h:Rest p) (ht:p.θ<0) (hs:Ascend.score p=0):locus p p.A=p:=by
  have ha:=tall h.toSun ht h.away hs.ge
  rw [score_star h.toSun ha] at hs
  have he:=sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (tail h.toSun ha).ne')
  rw [locus,←he,self h]
theorem locus_port (h:Sun p) (hq:1/3<p.q): star p (port p)=4*(-p.θ)/(3*p.q-1):=by
  have ha:=tail h ((hierarchy h hq).1.trans (hierarchy h hq).2)
  have hr:0<3*p.q-1:=by linarith only [hq]
  have hk:=h.k_pos
  unfold star
  field_simp
  unfold port;field_simp;unfold Params.k;ring
end Arch
end Chambers.Ascend.Dune

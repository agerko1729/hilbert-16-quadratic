import AscendDuneSplashStep261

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

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

def logV (p:Params) (x:ℝ):=3*p.k/(1+p.q)*Real.log (room p x)+2*Real.log (1+x)+
  (2*(p.q-2)/(1+p.q))*Real.log x
def beta (p:Params) (x:ℝ):=p.β*Real.exp (logV p x-logV p p.A)
def angl (p:Params) (x:ℝ):= -(p.q*x-p.k)*beta p x/(p.k*(1+x)^2)
def gainC (p:Params) (x:ℝ):=beta p x*(5-(1+2*p.q)*(1+x))/(x*(1+x)^3)
def time (p:Params) (x:ℝ):=(1+x)/room p x
def shift (p:Params) (x:ℝ):=Surge.go p (angl p x-p.θ)
def route (p:Params) (x:ℝ):=Arch.point (shift p x) x (beta p x)
def routeP (p:Params) (x:ℝ):=route p (-x)
namespace Up
variable (h:Up p)
include h
theorem positive_beta (x:ℝ):0<beta p x:=mul_pos h.away (Real.exp_pos _)
theorem margin {x:ℝ} (hx:x≤p.A):0<5-(1+2*p.q)*(1+x):=
  sub_pos.mpr ((mul_le_mul_of_nonneg_left (add_le_add_right hx 1) h.toSun.bank.le).trans_lt h.short)
theorem gain (hx:0<x) (hr:x≤p.A):0<gainC p x:=
  div_pos (mul_pos (h.positive_beta _) (h.margin hr)) (by positivity)
theorem ratio (hx:0<x) (hr:x≤p.A):0<time p x:=div_pos (add_pos zero_lt_one hx) (h.clear hr)
theorem logD (hx:0<x) (hr:x≤p.A):
    HasDerivAt (logV p)
      (-time p x*(-(p.q*x-p.k)/(1+x)^2+1/(1+x)+(5-(1+2*p.q)*(1+x))/(x*(1+x)^2))) x:=by
  have hv:=h.clear hr
  have ha:=h.left
  have ht:=((hasDerivAt_id' x).const_add 1).log (by positivity)
  have hh:HasDerivAt (room p) (-p.k) x:=by
    apply ((hasDerivAt_const x (1+p.q)).fun_sub ((hasDerivAt_id' x).const_mul p.k)).congr_deriv;ring
  apply ((((hh.log hv.ne').const_mul _).fun_add (ht.const_mul _)).fun_add
    (((hasDerivAt_id' x).log hx.ne').const_mul _)).congr_deriv
  unfold time
  field_simp
  unfold Shelf.room Params.k
  ring
theorem betaD (hx:0<x) (hr:x≤p.A):
    HasDerivAt (beta p) (-time p x*(p.k*angl p x+beta p x/(1+x)+gainC p x*(1+x))) x:=by
  have hk:=h.k_pos
  apply (((h.logD hx hr).sub_const _).exp.const_mul _).congr_deriv
  unfold angl gainC beta;field_simp
theorem angleD (hx:0<x) (hr:x≤p.A):HasDerivAt (angl p) (-time p x*gainC p x) x:=by
  have hk:=h.k_pos
  have hv:=h.clear hr
  have hu:=((((hasDerivAt_id' x).const_mul p.q).sub_const p.k).fun_neg).fun_mul (h.betaD hx hr)
  apply (hu.fun_div ((((hasDerivAt_id' x).const_add 1).fun_pow 2).const_mul p.k)
    (show p.k*(1+x)^2≠0 by positivity)).congr_deriv
  unfold time angl gainC
  norm_num
  field_simp
  unfold Shelf.room Params.k
  ring
theorem start_angle:angl p p.A=p.θ:=by
  have hs:=h.score
  have hk:=h.k_pos
  have ha:=h.pos
  simp only [angl,beta,sub_self,Real.exp_zero,mul_one]
  apply (div_eq_iff (by positivity)).mpr
  unfold Ascend.score at hs;linarith only [hs]
theorem start:route p p.A=p:=by
  simp only [route,shift,h.start_angle,sub_self,Surge.start,beta,Real.exp_zero,mul_one]
  exact Arch.self h.toRest
end Up
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

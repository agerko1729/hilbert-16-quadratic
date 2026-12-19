import AscendDuneRillReed261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

def swing (p:Params):=2/(1+p.A)-p.k
def drift (p:Params) (b:ℝ):= -p.k*p.θ-b/(1+p.A)
def tilt (p:Params) (b:ℝ):=(p.q*p.A-p.k)*b+p.k*(1+p.A)^2*p.θ
def rate (p:Params) (y:ℝ):= -(1+y)*p.t^2*((1+p.q)*y+p.q)/y^2
def adjust (p:Params):=p.β*(5-Focused.strength p)/((1+p.A)^2*W₁ p)
def speed (p:Params) (s:ℝ):=p.k*p.θ*(1+s)*(2*p.k+p.q-p.q*s)/(p.k-p.q*s)^2
theorem swing_value (h:Sun p):swing p=(1+p.q-p.k*p.A)/(1+p.A):=by
  have ha:=h.pos
  unfold swing Params.k;field_simp;ring
theorem speedD (hr:Reed p s):HasDerivAt (depth p) (speed p s) s:=by
  apply ((((((hasDerivAt_id' s).const_add 1).fun_pow 2).const_mul p.k).mul_const p.θ).fun_div
    (((hasDerivAt_id' s).const_mul p.q).const_sub p.k) hr.front.ne').congr_deriv
  unfold speed
  ring
theorem rateD (p:Params) (s y:ℝ):HasDerivAt (fun t=>P (point p t) y) (rate p y) s:=by
  let h:=hasDerivAt_id' s
  have hd:=((((h.const_sub 1).const_mul (1+p.q)).mul_const y).fun_sub (h.const_mul p.q))
  apply ((((hd.const_mul (p.t^2)).div_const (y^2)).const_add p.C).const_mul (1+y)).congr_deriv
  unfold rate;ring
set_option maxHeartbeats 1700000 in
theorem response (h:Sun p) (b:ℝ) (hn:y≠0) :
    (p.A-y)*(drift p b-swing p*rate p y)=
      (-p.k+y/(1+p.A))*(b-P p y)-tilt p b/(1+p.A)+y*(1+y)/(1+p.A)*Rock.K p y:=by
  have hk:=h.k_pos
  have hq:=h.left
  have ha:=h.pos
  rw [expand hn,expand' hn]
  unfold drift swing tilt rate D₁ E₁ Params.t Params.θ
  field_simp
  unfold Params.k;ring
theorem Seed.adjustment (h:Seed p):0<adjust p:=by
  have he:=h.front
  have hb:=h.away
  have ha:=h.pos
  have hs:=sub_pos.mpr h.size
  unfold adjust;positivity
theorem Seed.motion (h:Seed p):swing p*speed p p.A=drift p p.β+adjust p:=by
  have ha:=h.pos
  have he:0<p.k-p.q*p.A:=h.front
  unfold swing speed drift adjust Focused.strength W₁
  rw [←h.depth_eq]
  unfold depth
  generalize hv:p.k-p.q*p.A=B at he ⊢
  field_simp
  rw [←hv]
  unfold Params.k;ring
theorem Seed.rise (h:Seed p) (hy:y<0) (he:P p y=p.β) (hv:Rock.K p y=0):
    0<swing p*(speed p p.A-rate p y):=by
  have hw:=response h.toSun p.β hy.ne
  have hz:tilt p p.β=0:=h.score
  rw [he,hz,hv] at hw
  have hu:drift p p.β-swing p*rate p y=0:=(mul_eq_zero.mp (show (p.A-y)*_=0 by simpa using hw)).resolve_left (sub_pos.mpr (hy.trans h.pos)).ne'
  linarith only [hu,h.motion,h.adjustment]

end Stream.Rill
end Chambers.Ascend.Dune

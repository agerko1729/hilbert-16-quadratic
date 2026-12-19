import AscendDuneGladeSecant261
import AscendDuneRillVelocity261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Dune.Stream (lo D₁ E₁)
local notation "Φ"=>Stream.P
open Stream.Rill (total)
variable {P:Positive.Profile}

def label (p:Params) (A:ℝ):=(1+p.q)*p.t^2*(1-A+A^2)-A*p.C
def part (q u Y:ℝ):=Y*Real.exp (Real.log (1+Y/u)/(1-q))
theorem level (w:Sun p):p.j=label p p.A+p.A*Gap p:=by
  rw [Stream.Rill.j_value w,Stream.Rill.e_value w]
  unfold label Gap total Stream.Rill.H;rw [Stream.start w]
  have hv:=w.pos;field_simp;ring
theorem bound (h:Rail p P):total p<part p.q (-p.θ) (Gap p):=by
  obtain ⟨l,hl,h₀,hr⟩:=estimate h
  have hu:0<total p:=add_pos (One.sink_residue h.repr h.sink) h.toCold.beta
  have ha:=h.pos
  have hk:0<p.k:=sub_pos.mpr h.right
  have hv:=neg_pos.mpr h.theta
  have hG:0<Gap p:=pos_of_mul_pos_right ((mul_pos hl hu).trans h₀) ha.le
  let K:=1+Gap p/(-p.θ)
  have he:0<K:=by unfold K;positivity
  have hS:(p.A/l)^p.k < K:=by
    rw [Real.div_rpow ha.le hl.le,div_lt_iff₀ (Real.rpow_pos_of_pos hl _)]
    exact hr
  have hd:=Real.log_lt_log (Real.rpow_pos_of_pos (div_pos ha hl) _) hS
  rw [Real.log_rpow (div_pos ha hl)] at hd
  have hj:p.A/l<Real.exp (Real.log K/p.k):=by
    rw [←Real.exp_log (div_pos ha hl),Real.exp_lt_exp,lt_div_iff₀ hk]
    linarith only [hd]
  have hm:=mul_lt_mul_of_pos_left ((div_lt_iff₀ hl).mp hj) hG
  apply lt_of_mul_lt_mul_left (a:=l) _ hl.le
  change l*total p<l*(Gap p*Real.exp (Real.log K/p.k))
  linarith only [hm,h₀]
def minE (p:Params):=(p.C+(1+p.q)*p.t^2)*(1-p.A)-part p.q (-p.θ) ((p.j-label p p.A)/p.A)
theorem lower_e (h:Rail p P) (w:Sun p):minE p<p.e:=by
  have hu:(p.j-label p p.A)/p.A=Gap p:=by rw [level w,add_sub_cancel_left,mul_div_cancel_left₀ _ w.pos.ne']
  rw [minE,hu,Stream.Rill.e_value w]
  exact sub_lt_sub_left (bound h) _

end Glade

end Chambers.Ascend.Dune

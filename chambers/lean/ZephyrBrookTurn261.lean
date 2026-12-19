import ZephyrBrookGauge261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Brook
open Stream.Rill
variable {t:ℝ}
def dir (p:Params):Ascend.Base:= -Stream.Rill.wind p (push p) (-push p)
def V (p:Params):=speedF p (dir p)
def k₀ (p:Params) (a:ℝ):=(1+a)/X p a
theorem edge (h:High p):0<push p:=div_pos h.bright (sq_pos_of_pos (add_pos zero_lt_one h.pos))
theorem base_eq (h:High p):dir p=(-swing p,-drift p p.β-push p,0):=by
  unfold dir Stream.Rill.wind Stream.Rill.climb total Stream.Rill.H
  rw [Stream.start h.toSun,h.pole,zero_add,show tilt p p.β=Ascend.score p from rfl]
  have ha:=h.pos
  ext <;> dsimp [push] <;> field_simp <;> ring
theorem a_speed (h:High p):-swing p=X p p.A/(1+p.A):=by
  rw [swing_value h.toSun];unfold X;ring
theorem b_speed (h:High p):-drift p p.β-push p=p.β*(1+p.k+p.k*p.A)/(1+p.A)^2:=by
  have ht:=h.pos
  unfold drift push Ascend.score;field_simp;unfold Params.k;ring
namespace High
variable (h:High p)
include h
theorem positive (ht:p.A≤t):0<k₀ p t:=div_pos (add_pos zero_lt_one (h.pos.trans_le ht)) (h.larger ht)
theorem aD (ht:p.A≤t):k₀ p t*(dir (run p t)).1=1:=by
  rw [base_eq (h.high ht),a_speed (h.high ht)]
  have hX:=h.larger ht
  have hP:=h.pos.trans_le ht
  change (1+t)/X p t*(X p t/(1+t))=1
  field_simp
theorem bD (ht:p.A≤t):k₀ p t*(dir (run p t)).2.1=rateB p t:=by
  rw [base_eq (h.high ht),b_speed (h.high ht),(h.places ht).2]
  have hX:=h.larger ht
  have hP:=h.pos.trans_le ht
  change (1+t)/X p t*(b p t*(1+p.k+p.k*t)/(1+t)^2)=_
  unfold rateB;field_simp
theorem eD (ht:p.A≤t):HasDerivAt (fun s=>(run p s).e) (k₀ p t*(V (run p t)).2.1) t:=by
  have hv:HasDerivAt (fun u:ℝ=>u) (k₀ p t*(dir (run p t)).1) t:=by rw [h.aD ht];exact hasDerivAt_id' _
  have hh:=(h.derivative ht).congr_deriv (h.bD ht).symm
  apply (((hv.const_sub 1).const_mul (p.C+(1+p.q)*p.t^2)).fun_sub hh).congr_deriv
  change _=k₀ p t*(-(p.C+(1+p.q)*p.t^2)*(dir (run p t)).1-(dir (run p t)).2.1)
  ring
theorem track (ht:p.A≤t):Course.Track (run p) (V (run p t)) (k₀ p t) t:=by
  let v:=run p t
  let d:=dir v
  have hz:d.2.2=0:=by unfold d;rw [base_eq (h.high ht)]
  have hv:HasDerivAt (fun u:ℝ=>u) (k₀ p t*d.1) t:=by rw [h.aD ht];exact hasDerivAt_id' _
  have hh:HasDerivAt (fun s=>(run p s).e) (k₀ p t*ed v d) t:=h.eD ht
  have hn:0<d.1:=pos_of_mul_pos_right ((h.aD ht).trans_gt zero_lt_one) (h.positive ht).le
  refine ⟨fun _=>rfl,fun _=>rfl,hn.ne',h.positive ht,hv,hh,?_⟩
  apply (((hv.fun_mul ((hv.const_mul p.C).fun_add hh)).const_sub ((1+p.q)*p.t^2)).add_const 0).congr_deriv
  change _=k₀ p t*(d.2.2-(2*p.C*t+(run p t).e)*d.1-t*ed v d)
  rw [hz];ring
end High

end Brook

end Zephyr
end Chambers.Ascend.Dune

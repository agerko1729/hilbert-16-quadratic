import ZephyrBrookStone261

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
def ratio (p:Params) (s:ℝ):=X p s/(1+s)
def scale (p:Params) (s:ℝ):=X p s*Real.sqrt (ratio p s)
def key (p:Params):=p.β/scale p p.A
def b (p:Params) (s:ℝ):=key p*scale p s
def road (p:Params) (s:ℝ):=Arch.chart p s (b p s)
def run (p:Params) (s:ℝ):=param (road p s)
def rateB (p:Params) (s:ℝ):=b p s*(1+p.k+p.k*s)/((1+s)*X p s)
def score (p:Params) (s:ℝ):=(p.q*s-p.k)*b p s+p.k*(1+s)^2*p.θ
def push (p:Params):=Ascend.score p/(1+p.A)^2
structure High (p:Params):Prop extends Deep p where
  pole:p.α=0
  away:0<p.β
  bright:0<Ascend.score p
namespace High
variable (h:High p)
include h
theorem larger (ht:p.A≤t):0<X p t:=by
  have hu:=h.toDeep.limit
  unfold X at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_left ht h.k_pos.le]
theorem posR (ht:p.A≤t):0<ratio p t:=div_pos (h.larger ht) (add_pos zero_lt_one (h.pos.trans_le ht))
theorem posS (ht:p.A≤t):0<scale p t:=mul_pos (h.larger ht) (Real.sqrt_pos.mpr (h.posR ht))
theorem posK:0<key p:=div_pos h.away (h.posS le_rfl)
theorem posB (ht:p.A≤t):0<b p t:=mul_pos h.posK (h.posS ht)
theorem zero:b p p.A=p.β:=div_mul_cancel₀ _ (h.posS le_rfl).ne'
theorem first (hp:Good p):road p p.A=codeP p:=by rw [road,h.zero,Arch.origin (hp.rest h.pole)]
theorem initial (hp:Good p):run p p.A=p:=by rw [run,h.first hp,Shelf.recover]
theorem places (ht:p.A≤t):(run p t).α=0∧(run p t).β=b p t:=Arch.zeros h.toSun (h.pos.trans_le ht)
theorem score_eq (ht:p.A≤t):Ascend.score (run p t)=score p t:=by rw [Ascend.score,(h.places ht).2];rfl
theorem deep (ht:p.A≤t):Deep (run p t):=by
  refine ⟨Arch.sun h.toSun (h.pos.trans_le ht),h.height.trans ?_,h.short,h.angle⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_right ht _) (by linarith only [h.left])
theorem smallR (ht:p.A≤t):ratio p t≤1:=by
  apply (div_le_one (add_pos zero_lt_one (h.pos.trans_le ht))).mpr
  unfold X Params.k
  linarith only [h.left,mul_pos h.left (h.pos.trans_le ht)]
theorem bound (ht:p.A≤t):b p t≤key p*t:=by
  apply mul_le_mul_of_nonneg_left _ h.posK.le
  have hh:=mul_le_of_le_one_right (h.larger ht).le (Real.sqrt_le_one.mpr (h.smallR ht))
  refine hh.trans ?_
  unfold X Params.k
  linarith only [h.left,mul_pos h.left (h.pos.trans_le ht)]
theorem derivative (ht:p.A≤t):HasDerivAt (b p) (rateB p t) t:=by
  have hA:=add_pos zero_lt_one (h.pos.trans_le ht)
  have hR:=h.posR ht
  have hX:=h.larger ht
  have hv:=hasDerivAt_id' t
  have hd:HasDerivAt (X p) p.k t:=by
    apply ((((hv.const_mul p.k).sub_const 1).sub_const p.q)).congr_deriv;ring
  have hr:HasDerivAt (ratio p) (2/(1+t)^2) t:=by
    apply (hd.fun_div (hv.const_add 1) hA.ne').congr_deriv
    unfold X Params.k;ring
  apply ((hd.fun_mul (hr.sqrt hR.ne')).const_mul (key p)).congr_deriv
  have hp:=Real.sqrt_pos.mpr hR
  have hk:Real.sqrt (ratio p t)^2*(1+t)=X p t:=by
    rw [Real.sq_sqrt hR.le,ratio,div_mul_cancel₀ _ hA.ne']
  unfold rateB b scale
  field_simp
  linear_combination -key p*hk
theorem smooth (ht:p.A≤t):ContinuousAt (road p) t:=by
  have hv:ContinuousAt (b p) t:=(h.derivative ht).continuousAt
  unfold road Arch.chart
  fun_prop
end High

end Brook

end Zephyr
end Chambers.Ascend.Dune

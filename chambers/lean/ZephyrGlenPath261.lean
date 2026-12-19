import ZephyrLakeEnd261
import AscendDuneRillRisk261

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

namespace Glen
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
def a (p:Params) (t:ℝ):=stop p+(p.A-stop p)*Real.exp (-p.k*t)
def c₀ (p:Params):=p.k*p.θ*(p.A-stop p)/p.q
def b (p:Params) (t:ℝ):=(p.β+2*p.θ+c₀ p)*Real.exp (-t)-2*p.θ-c₀ p*Real.exp (-p.k*t)
def road (p:Params) (t:ℝ):=Arch.chart p (a p t) (b p t)
def run (p:Params) (t:ℝ):=param (road p t)
def S (p:Params) (t:ℝ):=(p.q*a p t-p.k)*b p t+p.k*(1+a p t)^2*p.θ
def D (p:Params) (t:ℝ):=(1+2*p.q)*(1+a p t)
theorem road_reg (p:Params):ContDiff ℝ 2 (road p):=by unfold road Arch.chart a b;fun_prop
theorem S_reg (p:Params):Continuous (S p):=by unfold S a b;fun_prop
theorem first (h:Air p):road p 0=codeP p:=by
  have ha:a p 0=p.A:=by simp [a]
  have hb:b p 0=p.β:=by simp [b];ring
  rw [road,ha,hb,Arch.origin (h.toGood.rest h.level)]
theorem initial (h:Air p):run p 0=p:=by rw [run,first h,Shelf.recover]
variable (h:Sun p)
include h
theorem scale: p.k*(1+stop p)=2:=by unfold stop;field_simp [h.k_pos.ne'];unfold Params.k;ring
theorem within (ht:0≤t):a p t∈zone p:=by
  have hr:=Real.exp_pos (-p.k*t)
  have hh:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.k_pos.le) ht)
  unfold zone a
  rcases le_total p.A (stop p) with hu|hu
  · rw [uIcc_of_le hu]
    exact ⟨by linarith only [mul_le_mul_of_nonpos_left hh (sub_nonpos.mpr hu)],
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hr.le)⟩
  rw [uIcc_of_ge hu]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) hr.le),
    by linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu)]⟩
theorem sub (ht:0≤t):Sun (run p t):=Arch.sun h (zone_pos h (within h ht))
theorem places (ht:0≤t):(run p t).α=0∧(run p t).β=b p t:=Arch.zeros h (zone_pos h (within h ht))
theorem score_eq (ht:0≤t):Ascend.score (run p t)=S p t:=by rw [Ascend.score,(places h ht).2];rfl
theorem aD (t:ℝ):HasDerivAt (a p) (2-p.k*(1+a p t)) t:=by
  apply (((((hasDerivAt_id' t).const_mul (-p.k)).exp).const_mul (p.A-stop p)).const_add (stop p)).congr_deriv
  unfold a;linarith only [scale h]
theorem bD (t:ℝ):HasDerivAt (b p) (-p.k*(1+a p t)*p.θ-b p t) t:=by
  let v:=hasDerivAt_id' t
  have hh:=(v.fun_neg.exp.const_mul (p.β+2*p.θ+c₀ p)).sub_const (2*p.θ)
  apply (hh.fun_sub (((v.const_mul (-p.k)).exp).const_mul (c₀ p))).congr_deriv
  have he:p.q*c₀ p=p.k*p.θ*(p.A-stop p):=mul_div_cancel₀ _ h.left.ne'
  have hu:p.k+p.q=1:=by unfold Params.k;ring
  unfold a b
  linear_combination p.θ*(scale h)-Real.exp (-p.k*t)*he+c₀ p*Real.exp (-p.k*t)*hu

end Glen

end Zephyr
end Chambers.Ascend.Dune

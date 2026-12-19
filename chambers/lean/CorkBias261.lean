import CorkBerth261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Basin
open FourCycles FourCycles.Saddle
variable {v:Params}
def leave (v:Params):=v.α<v.A*(v.β-(1+v.A)*v.θ)
def mild (v:Params):=v.α<v.A*v.β/2
structure Load (v:Params):Prop where
  mode:v.indefinite
  size:2≤v.A
  depth:2*(1+v.A)*v.θ<v.β
  missing:¬mild v
  low:v.q<1/3
def limitSlope (v:Params):=v.γ-v.k*v.θ
def normSlope (v:Params) (y:ℝ):=
  -v.θ+v.β*(1-v.q*y/v.k)/(1+y)^2-v.α*(v.A+v.q*y/v.k)/(y-v.A)^2
namespace Load
variable (hK:Load v)
include hK
theorem hk:0<v.k:=sub_pos.mpr hK.mode.2.2.2
theorem theta:0<v.θ:=theta_pos _ hK.mode
theorem beta:0<v.β:=(mul_pos (mul_pos two_pos (add_pos one_pos hK.mode.1)) hK.theta).trans hK.depth
theorem full:v.A*v.β/2≤v.α:=le_of_not_gt hK.missing
theorem alpha:0<v.α:=(half_pos (mul_pos hK.mode.1 hK.beta)).trans_le hK.full
theorem formula (hy:0<y) (hn:y≠v.A):
    Saddle.slope v y=v.γ+v.k*normSlope v y*(y^2/((y-v.A)*(1+y))):=by
  have hk:=hK.hk
  have hs:=S_pos v hy
  have hh:=sub_ne_zero.mpr hn
  unfold Saddle.slope regularD Sd Jd poleD heightD normSlope
  field_simp
  ring
theorem bound (hy:0<y):normSlope v y≤ -v.θ+v.β/(1+y)^2-v.α*v.A/(y-v.A)^2:=by
  have ht:=div_pos (mul_pos hK.mode.2.2.1 hy) hK.hk
  have he:=div_le_div_of_nonneg_right (show v.β*(1-v.q*y/v.k)≤v.β by
    linarith only [mul_pos hK.beta ht]) (sq_nonneg (1+y))
  have hf:=div_le_div_of_nonneg_right (show v.α*v.A≤v.α*(v.A+v.q*y/v.k) by
    linarith only [mul_pos hK.alpha ht]) (sq_nonneg (y-v.A))
  exact sub_le_sub (add_le_add_right he _) hf
theorem right (hy:v.A<y):Saddle.slope v y<limitSlope v:=by
  have hh:=hK.mode.1.trans hy
  have ht:=sub_pos.mpr hy
  have ha:=hK.alpha
  have hq:=hK.mode.1
  have he:v.β<v.α*v.A:=by
    linarith only [hK.full,mul_nonneg (sub_nonneg.mpr hK.size) hK.beta.le,
      mul_nonneg (sub_nonneg.mpr hK.size) ha.le,hK.beta]
  have hu:v.β/(1+y)^2<v.α*v.A/(y-v.A)^2:=by
    apply lt_of_lt_of_le (div_lt_div_of_pos_right he (by positivity))
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ ht.le (by linarith only [hq]) _
  have hc:normSlope v y< -v.θ:=by linarith only [hK.bound hh,hu]
  have hr:1≤y^2/((y-v.A)*(1+y)):=by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_nonneg hh.le (show 0≤v.A-1 by linarith only [hK.size]),hq]
  rw [hK.formula hh hy.ne']
  unfold limitSlope
  linarith only [mul_lt_mul_of_pos_left hc hK.hk,mul_le_mul_of_nonpos_left hr
    (mul_neg_of_pos_of_neg hK.hk (hc.trans (neg_neg_of_pos hK.theta))).le]
end Load
end Basin
end Chambers.Sct.Inlet

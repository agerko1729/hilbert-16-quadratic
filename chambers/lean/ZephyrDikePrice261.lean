import ZephyrDikeBound261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Dike
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (horiz)
open Stream.Rill (total read body wind)
open Slope (Peak dry cost₀ price)
variable {p d:Params} {m:Plane} {x y s t ℓ:ℝ}

open ChamberCoercive (step drive num loss eta)
open ChamberLoopBarrier (dA dminus)
open FourCycles.Variation (κ)
theorem price_pos (w:Slope.Peak d):0<price d:=mul_pos w.scale_pos (div_pos w.cost_pos w.charge_pos)
theorem price_eq (w:Slope.Peak d):price d=num d.q d.A (total d) d.θ*loss d.q d.A (eta d.q d.A d.α d.β 1):=by
  have hA:=w.pos
  have hq:=w.left
  have hk:0<1-d.q:=w.k_pos
  have hd:0<dA d.q d.A:=by
    unfold dA;rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_right w.over_one (mul_pos hq (add_pos zero_lt_one hq)),sq_pos_of_pos hq]
  let S:=d.α*dA d.q d.A+d.β*dminus d.q d.A
  have hv:Slope.d₂ d=d.k*S:=by
    rw [Slope.charge_eq w.toSun]
    unfold Slope.gain Slope.debt Slope.dry S dA dminus Params.k
    field_simp;ring
  have hS:S≠0:=right_ne_zero_of_mul (hv.symm.trans_ne w.charge_pos.ne')
  have hu:κ d=d.α*(1+d.A)/d.A:=by unfold κ Params.α;field_simp
  unfold price
  rw [Slope.cost_eq w.toSun,hv,hu]
  unfold loss eta
  rw [one_mul]
  change (d.α*(1+d.A)/d.A)*(cost₀ d/(d.k*S))=
      cost₀ d*(d.α*dA d.q d.A/S*(1+d.A)/(d.k*d.A*dA d.q d.A))
  have :=w.k_pos
  field_simp
def flow (d:Params) (s t:ℝ):= -wind d s (-t)
theorem slopeA (w:Slope.Peak d) (s t:ℝ):(flow d s t).1=step d.q d.A:=by
  have :=w.pos
  change -(2/(1+d.A)-d.k)=_
  unfold step ChamberCoercive.X ChamberCoercive.k Params.k;field_simp;ring
theorem slopeK (d:Params) (s t:ℝ):(flow d s t).2.1=total d/(1+d.A)+d.k*d.θ-s:=by
  change -(-d.k*d.θ-total d/(1+d.A)+s)=_;ring
theorem slopeP (w:Slope.Peak d) (t:ℝ):(flow d (price d) t).2.1=
    drive d.q d.A (d.α+d.β) d.θ (eta d.q d.A d.α d.β 1):=by
  rw [slopeK,price_eq w];rfl
end Chambers.Ascend.Dune.Zephyr.Dike
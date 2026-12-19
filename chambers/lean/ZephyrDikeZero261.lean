import ZephyrDikeFee261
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
open Motion (col)
namespace Grid
variable (b:Grid p) {u:Base}

open Stream.Rill (line)
theorem cap_deriv (w:Slope.Peak d) (hq:d.q=p.q) (s t:ℝ):
    HasDerivAt (fun x=>capFn p (line d (flow d s t) x)) (capFn p (read d)/(1+d.A)) 0:=by
  unfold capFn;rw [←hq]
  let A:=fun t'=> (line d (flow d s t) t').1
  have hA:HasDerivAt A (step d.q d.A) 0:=by rw [←slopeA w s t];exact (motion ..).fst
  have h₀:A 0=d.A:=by simp [A,line,Stream.Rill.read]
  have hk:0<ChamberCoercive.k d.q:=w.k_pos
  have hx:0<ChamberCoercive.X d.q d.A:=w.tall
  have h:=w.pos
  have hX:HasDerivAt (fun x=>ChamberCoercive.X d.q (A x)) (ChamberCoercive.k d.q*step d.q d.A) 0:=
    ((hA.const_mul _).sub_const 1).sub_const d.q
  have hh:=hX.rpow_const (p:=(ChamberCoercive.k d.q)⁻¹) (.inl (by rw [h₀];exact hx.ne'))
  apply hh.congr_deriv
  rw [h₀,Real.rpow_sub_one hx.ne'];unfold step ChamberCoercive.U
  change _=(ChamberCoercive.X d.q d.A)^(ChamberCoercive.k d.q)⁻¹/(1+d.A)
  field_simp
theorem num_deriv (w:Slope.Peak d) (hq:d.q=p.q) (hc:d.C=p.C) (s t:ℝ):
    HasDerivAt (fun x=>num p.q (line d (flow d s t) x).1 (line d (flow d s t) x).2.1 p.θ) (cost₀ d/(1+d.A)-s) 0:=by
  rw [←angle hq hc,←hq]
  let F:=line d (flow d s t)
  have hA:HasDerivAt (fun x=>(F x).1) (step d.q d.A) 0:=by rw [←slopeA w s t];exact (motion ..).fst
  have hK:HasDerivAt (fun x=>(F x).2.1) (total d/(1+d.A)+d.k*d.θ-s) 0:=by rw [←slopeK d s t];exact (motion ..).snd.fst
  have hq:=w.left
  have ha:=w.pos
  apply (hK.fun_add ((((hA.sub_const 1).mul_const d.k).mul_const d.θ).div_const d.q)).congr_deriv
  unfold step total cost₀ ChamberCoercive.X ChamberCoercive.k Params.k;field_simp;ring
theorem zero_deriv (w:Slope.Peak d) (hq:d.q=p.q) (hc:d.C=p.C) (hs:0<s) (t:ℝ)
    (he:b.fee 0 (read d)=0):col (b.fee 0) (flow d s t) (read d)<0:=by
  have hh:=b.along w hq 0 (flow d s t)
  have ht:HasDerivAt (fun x=>b.fee 0 (line d (flow d s t) x)) (-s) 0:=by
    simp only [fee,Real.rpow_zero,one_mul,mul_one]
    apply ((num_deriv w hq hc s t).fun_sub ((cap_deriv w hq s t).const_mul b.B)).congr_deriv
    rw [b.fee_eq hq hc,Real.rpow_zero,Real.rpow_zero,one_mul,mul_one,sub_eq_zero] at he
    rw [cap_eq hq,he];ring
  exact (hh.unique ht).trans_lt (neg_neg_of_pos hs)
end Grid
end Chambers.Ascend.Dune.Zephyr.Dike
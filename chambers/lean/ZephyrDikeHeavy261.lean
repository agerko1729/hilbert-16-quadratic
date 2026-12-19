import ZephyrDikeZero261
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
theorem heavy (w:Slope.Peak d) (hq:d.q=p.q) (hc:d.C=p.C) (hx:Cross d m x)
    (hd:deriv (Duets.D d m) x≤0) (ha:b.T≤d.A) (hv:b.Valid d) (t:ℝ)
    (he:b.fee b.τ (read d)=0):col (b.fee b.τ) (flow d (price d) t) (read d)<0:=by
  have hθ:=angle hq hc
  have hh:ChamberCoercive.Large d.q d.A∧ChamberCoercive.Higher d.q d.A d.θ b.B:=by
    rw [hθ,hq];exact b.large _ ha
  have hR:ChamberCoercive.R d.q d.A d.α d.β d.θ≤b.B:=by
    rw [ratio,div_le_iff₀ (Real.rpow_pos_of_pos w.tall _)];exact hv.1
  have hτ:b.τ≤ChamberCoercive.time d.q d.θ b.B:=by rw [hθ,hq];exact b.slow
  let F:=line d (flow d (price d) t)
  let a:=fun u=>(F u).1
  let K:=fun u=>(F u).2.1
  let V:=fun u=>capFn p (F u)
  let R:=fun u=>(a u)^b.τ*ChamberCoercive.R d.q (a u) (K u) 0 d.θ
  have hf:F 0=read d:=by simp [F]
  have hah:a 0=d.A:=by unfold a;rw [hf];rfl
  have hKh:K 0=d.α+d.β:=by unfold K;rw [hf];rfl
  have hA:HasDerivAt a (step d.q d.A) 0:=by rw [←slopeA w (price d) t];exact (motion ..).fst
  have hK:HasDerivAt K (drive d.q d.A (d.α+d.β) d.θ (eta d.q d.A d.α d.β 1)) 0:=by
    rw [←slopeP w t];exact (motion ..).snd.fst
  obtain ⟨G,P,hP,hu,hr⟩:=returns hx hd
  have hD:deriv R 0<0:=ChamberCoercive.decreases hh.1 w.angle w.inner w.outer hP hu hr hh.2 hR
    zero_le_one (by norm_num) hτ hah hKh hA hK
  have hV:0<V 0:=by unfold V;rw [hf,cap_eq hq];exact Real.rpow_pos_of_pos w.tall _
  have hL:HasDerivAt V (capFn p (read d)/(1+d.A)) 0:=cap_deriv w hq _ _
  have hr:(fun u=>b.fee b.τ (F u)) =ᶠ[𝓝 0] (fun u=>(R u-b.B*b.T^b.τ)*V u):=by
    filter_upwards [hL.continuousAt.eventually_ne hV.ne'] with u hu
    have hk:ChamberCoercive.R d.q (a u) (K u) 0 d.θ=num p.q (a u) (K u) p.θ/V u:=by
      unfold ChamberCoercive.R;rw [add_zero,hθ,hq];rfl
    unfold R;rw [hk]
    change (a u)^b.τ*num p.q (a u) (K u) p.θ-b.B*b.T^b.τ*V u=_
    field_simp
  have hz:R 0-b.B*b.T^b.τ=0:=(mul_eq_zero.mp (hr.self_of_nhds.symm.trans ((congrArg (b.fee b.τ) hf).trans he))).resolve_right hV.ne'
  have hh:=((differentiableAt_of_deriv_ne_zero hD.ne).hasDerivAt.sub_const (b.B*b.T^b.τ)).fun_mul hL
  have ht:HasDerivAt (fun u=>b.fee b.τ (F u)) (deriv R 0*V 0) 0:=by
    simpa only [hz,zero_mul,add_zero] using hh.congr_of_eventuallyEq hr
  exact ((b.along w hq b.τ _).unique ht).trans_lt (mul_neg_of_neg_of_pos hD hV)
end Grid
end Chambers.Ascend.Dune.Zephyr.Dike
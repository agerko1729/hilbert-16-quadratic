import LagoonBalance261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Straight
open Lagoon (power power_d)
open Chambers.Sct.Inlet.Hit (Y Q)
variable {a:Sheet} {z:ℝ→Plane} {r:ℝ} (h:a.Straight)
include h
theorem dY (hz:HasDerivAt z (r • vel (a.F 0) (z t)) t):
    HasDerivAt (Y ∘ z) (r*Q (z t)) t:=by
  have hy:HasDerivAt (fun s=>(z s).2) (r*(vel (a.F 0) (z t)).2) t:=hz.snd
  rw [a.transverse] at hy
  exact hy.const_add 1
theorem dN (hz:HasDerivAt z (r • vel (a.F 0) (z t)) t):
    HasDerivAt (a.wall ∘ z) (r*a.drift (z t)*a.wall (z t)) t:=by
  have hy:HasDerivAt (fun s=>(z s).2) (r*(vel (a.F 0) (z t)).2) t:=hz.snd
  have hx:HasDerivAt (fun s=>(z s).1) (r*(vel (a.F 0) (z t)).1) t:=hz.fst
  refine ((hx.add_const _).fun_sub (hy.const_mul _)).congr_deriv ?_
  have he:=a.flow_wall 0 (z t)
  rw [side,h.cut,zero_mul,add_zero] at he
  linear_combination r*he
theorem derivative (hy:0<Y (z t)) (hw:a.wall (z t)≠0 ∨ ∀ᶠ s in 𝓝 t,a.wall (z s)=0)
    (hz:HasDerivAt z (r • vel (a.F 0) (z t)) t):
    HasDerivAt (a.totalX ∘ z) (r*a.riseX (z t)) t:=by
  have hY:=h.dY hz
  have hN:=h.dN hz
  have hW:=power_d (z:=a.wall ∘ z) (r:=r*a.drift (z t)) h.ex_pos hN hw
  have hl:=hY.log hy.ne'
  have hA:HasDerivAt (fun s=>a.weightX (Real.log (Y (z s))))
      (a.weightX (Real.log (Y (z t)))*(-a.knotGain*(r*Q (z t)/Y (z t)))) t:=(hl.const_mul (-a.knotGain)).exp
  have hI:= (h.dIntegralX _).comp t hl
  have hG:= (a.dvalueX _).comp t hY
  have hd:=((hA.fun_mul hW).fun_mul (((hY.const_mul a.coeffN).fun_mul hN).fun_add hG)).neg.fun_sub hI
  refine hd.congr_deriv ?_
  have he:=h.zeroX hy.ne'
  have hh:a.coeffN*(1+a.ex)=a.ex:=div_mul_cancel₀ _ (add_pos one_pos h.ex_pos).ne'
  dsimp only [comp_apply,densityX,riseX]
  rw [Real.exp_log hy]
  rw [a.Qwet]
  field_simp at he ⊢
  linear_combination -r*a.weightX (Real.log (Y (z t)))*power a.ex (a.wall (z t))*
    (Y (z t)*a.wall (z t)+a.valueX (Y (z t)))*he-
    r*a.weightX (Real.log (Y (z t)))*power a.ex (a.wall (z t))*Y (z t)^2*a.wall (z t)*a.drift (z t)*hh
theorem rising (hp:0<Y p) (hy:p.2≠0):0≤a.riseX p:=by
  rcases eq_or_ne (Q p) 0 with he|he
  · simp [riseX,he]
  exact (h.upward hp hy he).le
end Sheet.Straight
end Chambers.Sct.Inlet

import SkiesNearby261
import TestModal261

/-! Strict first focus coefficient at either extreme trace wall.
The numerator is positive in the three gaps from the extreme
root to the other roots. -/
open Set Function
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Tests
open Offset (Raw)
open FourCycles.Focus.General (D4_formula)

theorem osc_sign {b : Raw} {m : Plane} {x P R S : ℝ}
    (ht : tr b.make m=0) (hd : 0<det b.make m) (hy : m.2 ≠ 0)
    (hx : 0<x) (hp : 0<x+P) (hr : 0<x+R) (hs : 0<x+S) (hk : 1 < b.q)
    (hm : m.1/m.2= -x^2)
    (hv : det b.make m/m.2^2=b.q*x*(x+P)*(x+R)*(x+S))
    (hb : b.B=(b.q+1)*x^2+b.q*(P+R+S)*x)
    (hc : b.C= -b.q*x*P*R*S) : 0 < (Real.sqrt (det b.make m)/m.2)^3*Hopf.first b.make m := by
  let k := b.q
  let A := x+P
  let B := x+R
  let C := x+S
  let D := A*B+B*C+A*C
  let N := k*x*(A+B+C)+2*x^2
  let v := Real.sqrt (det b.make m)/m.2
  have vk : v^2=k*x*A*B*C := by unfold v;rw [div_pow,Real.sq_sqrt hd.le];exact hv
  have hn : v ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hd).ne' hy
  have hN : 0 < N := add_pos (mul_pos (mul_pos (zero_lt_one.trans hk) hx) (add_pos (add_pos hp hr) hs))
    (mul_pos (by norm_num) (sq_pos_of_pos hx))
  have hD : 0 < D := add_pos (add_pos (mul_pos hp hr) (mul_pos hr hs)) (mul_pos hp hs)
  have hA : 0<A := hp
  have hB : 0<B := hr
  have hC : 0<C := hs
  have hK : 1<k := hk
  have hE : 0 < N*D-(2*k+1)*x*A*B*C := by
    have hq : 0 < A^2*(B+C)+B^2*(C+A)+C^2*(A+B) := by positivity
    have hu : 0 < (k-1)*x*A*B*C := by positivity
    have ht : 0 < 2*x^2*D := by positivity
    unfold N D at *
    linarith only [mul_pos (mul_pos (zero_lt_one.trans hK) hx) hq,hu,ht]
  have he : v^3*Hopf.first b.make m=(k-1)*N*v^2 + k*x^2*(N*D-(2*k+1)*x*A*B*C) := by
    rw [Hopf.first,modal ht hd hy,D4_formula]
    simp only [model,hm,show Real.sqrt (det b.make m)/m.2=v from rfl]
    have h₁ : b.B+(2*b.q+1)*x^2 = N := by rw [hb];unfold N A B C k;ring
    have h₂ : (b.q-1)*x^4+b.B*x^2+b.C = k*x^2*D-v^2 := by
      rw [vk,hb,hc];unfold D A B C k;ring
    rw [show (b.q-1)*(-x^2)^2-b.B*(-x^2)+b.C=k*x^2*D-v^2 by linarith only [h₂],
      show b.B+(1-2*b.q)*(-x^2)=N-2*x^2 by linarith only [h₁]]
    change _=_
    field_simp
    unfold k at vk ⊢
    linear_combination -(2*b.q+1)*x^2*vk
  rw [show Real.sqrt (det b.make m)/m.2=v from rfl,he]
  positivity

end Chambers.Skies

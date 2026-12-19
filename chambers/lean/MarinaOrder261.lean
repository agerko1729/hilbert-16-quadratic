import MarinaMotion261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
def X (q B C:ℝ) (u:Plane):=(1-q)*u.1^2-B*u.1*u.2*q-C*u.2^2*q^2
def Y (q B C:ℝ) (u:Plane):= -2*B*u.1^2+(B^2*q-4*C*q^2+C)*u.1*u.2
def Z (q B C:ℝ) (u:Plane):=(B^2+(1-4*q)*C)*u.1^2-B*C*u.1*u.2+C^2*q*u.2^2
theorem angular:
    let u:=phase q C t
    wedge m (act (R q B C t) m)=u.2*(X q B C u*m.1^2+Y q B C u*m.1*m.2+Z q B C u*m.2^2):=by
  simp [R,M,N,frame,beam,wedge,act,compose,X,Y,Z,phase];ring
private theorem pos {x y z:ℝ} (hx:0<x) (hd:y^2<4*x*z) (hn:m≠0):
    0<x*m.1^2+y*m.1*m.2+z*m.2^2:=by
  by_cases hh:m.2=0
  · have he:m.1≠0:=fun ha=>hn (Prod.ext ha hh)
    simp only [hh,mul_zero,zero_pow (by decide:2≠0),add_zero]
    exact mul_pos hx (sq_pos_of_ne_zero he)
  apply pos_of_mul_pos_right _ (by linarith:0≤4*x)
  nlinarith only [mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hh),sq_nonneg (2*x*m.1+y*m.2)]
def Clear (q B C t:ℝ):Prop:=∀ p:Plane,p≠0→0<wedge p (act (R q B C t) p)
theorem visible (hq:q<0) (hc:0<C):∀ᶠ t in 𝓝[>] (0:ℝ),Clear q B C t:=by
  let x:=X q B C ∘ phase q C
  let y:=Y q B C ∘ phase q C
  let z:=Z q B C ∘ phase q C
  have ha:0<x 0:=by simp [x,X,phase];linarith
  have hb:y 0^2<4*x 0*z 0:=by
    simp [x,y,z,X,Y,Z,phase]
    nlinarith only [mul_pos (by linarith:0<1-q) (mul_pos (by linarith:0<1-4*q) hc),
      mul_nonpos_of_nonpos_of_nonneg hq.le (sq_nonneg B)]
  have hx:Continuous x:=by unfold x X phase;fun_prop
  have hy:Continuous y:=by unfold y Y phase;fun_prop
  have hz:Continuous z:=by unfold z Z phase;fun_prop
  have ht:∀ᶠ t in 𝓝 (0:ℝ),0<x t ∧ y t^2<4*x t*z t ∧ t<Real.pi:=
    (hx.continuousAt.eventually_const_lt ha).and (((hy.pow 2).continuousAt.eventually_lt
      ((continuous_const.mul hx).mul hz).continuousAt hb).and (eventually_lt_nhds Real.pi_pos))
  filter_upwards [eventually_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with t ht hh p hp
  rw [angular]
  exact mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi ht hh.2.2)
    (Real.sqrt_pos.mpr (neg_pos.mpr (mul_neg_of_neg_of_pos hq hc)))) (pos hh.1 hh.2.1 hp)
theorem Clear.turn (h:Clear q B C t):Wheel.Turns (poly q B C L) (direct q B C L t):=by
  intro p
  rw [velocity]
  by_cases hz:vel (poly q B C L) p=0
  · exact .inl ⟨hz,by rw [hz,act_zero]⟩
  exact .inr (h _ hz)

end Chambers.Rock.Marina

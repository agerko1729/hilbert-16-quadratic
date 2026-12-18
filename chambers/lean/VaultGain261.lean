import VaultFormula261

/-! The angular margin of a repelling endpoint improves along the
    positive D direction at fixed q, scaled excess trace and residual
    quadratic ratio. Both squares in the margin increase separately. -/
open Set
noncomputable section
namespace Chambers.Fence.Vault
variable {q a w d : ℝ}
def L (q a w d : ℝ) := (q+a)*(1+d)+2+q*w
def N (q a d : ℝ) := a*(1+d)+(1+2*q)
def gain (q a w d : ℝ) := d*L q a w d ^2 / N q a d ^2

theorem gain_rate (hq : 0<q) (ha : 0<a) (hw : 0≤w) (hw' : w≤2) (hd : 0<d) :
    0<deriv (gain q a w) d := by
  let M := L q a w d
  let A := N q a d
  have hm : 2<M := by
    have ht : 0<(q+a)*(1+d) := by positivity
    unfold M L;linarith only [ht,mul_nonneg hq.le hw]
  have hr : a*d<A := by unfold A N;linarith only [ha,hq]
  have hp := (mul_pos ha hd).trans hr
  have hdiff : -a<A*(q+a)-M*a := by
    unfold A M L N
    linarith only [hq,sq_nonneg q,mul_nonneg (mul_pos hq ha).le (sub_nonneg.mpr hw')]
  have ht : 0<M*A+2*d*(A*(q+a)-M*a) := by
    linarith only [mul_lt_mul_of_pos_left hdiff hd, mul_lt_mul_of_pos_right hm hp,hr]
  have h₁ : HasDerivAt (L q a w) (q+a) d := by
    unfold L
    simpa only [mul_one] using
      (((((hasDerivAt_id' d).const_add 1).const_mul (q+a)).add_const 2).add_const (q*w))
  have h₂ : HasDerivAt (N q a) a d := by
    unfold N
    simpa only [mul_one] using ((((hasDerivAt_id' d).const_add 1).const_mul a).add_const (1+2*q))
  have hg := ((hasDerivAt_id' d).mul (h₁.pow 2)).div (h₂.pow 2) (pow_ne_zero 2 hp.ne')
  have he : deriv (gain q a w) d=M*(M*A+2*d*(A*(q+a)-M*a))/A^3 := by
    change deriv (((fun x => x)*(L q a w)^2)/(N q a)^2) d=_
    rw [hg.deriv]
    simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul]
    change ((M^2+d*(2*M*(q+a)))*A^2-d*M^2*(2*A*a))/(A^2)^2=_
    field_simp;ring
  rw [he];exact div_pos (mul_pos (by linarith only [hm]) ht) (pow_pos hp 3)

theorem gain_mono (hq : 0<q) (ha : 0<a) (hw : 0≤w) (hw' : w≤2) : MonotoneOn (gain q a w) (Ioi 0) := by
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro d hd
    change 0<d at hd
    apply ContinuousAt.continuousWithinAt
    unfold gain L N;fun_prop (disch:=positivity)
  exact fun d hd => gain_rate hq ha hw hw' (interior_subset hd)
end Chambers.Fence.Vault

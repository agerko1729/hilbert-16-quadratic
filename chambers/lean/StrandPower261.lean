import StrandPanel261

/-! A graph barrier on the ascending arc
    with exponent strictly between q and 1/3. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
namespace Wing
def K (r H y:ℝ):=H^(2-2*r)*y^r/2
variable {r H y z:ℝ}
theorem Kpos (h:0<H) (hy:0<y):0<K r H y:=by unfold K;positivity
theorem mono (h:0<H) (hr:0<r) (hy:0<y) (he:y≤z):K r H y≤K r H z:=by
  unfold K
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le he hr.le) (by positivity)) (by norm_num)
theorem roof (h:0<H):K r H (H^2)=H^2/2:=by
  rw [K,←Real.rpow_natCast_mul h.le,←Real.rpow_add h]
  simp
theorem blend (h:0<H) {T:ℝ} (ht:0<T): K r H (T/H)=H*(H^(1-3*r)*T^r/2):=by
  rw [K, Real.div_rpow ht.le h.le]
  have he:H^(2-2*r)/H^r=H*H^(1-3*r):=by
    rw [←Real.rpow_sub h,show (2-2*r)-r=1+(1-3*r) by ring,Real.rpow_add h,Real.rpow_one]
  rw [show H^(2-2*r)*(T^r/H^r)=H^(2-2*r)/H^r*T^r by ring,he];ring
theorem either (hr:0<r) (hu:r<1/3) (J:ℝ) (hj:0<J):
    ∀ᶠ H:ℝ in atTop,∀ y>0,∀ D:ℝ,1/4≤D → J*H≤K r H y ∨ J*H≤D/y:=by
  let T:=1/(4*J)
  have ht:0<T:=by unfold T;positivity
  have hr':0<T^r:=by positivity
  have hu:0<1-3*r:=by linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop hu).eventually (eventually_ge_atTop (2*J/T^r))]
    with H hH he y hy D hD
  rcases le_total (T/H) y with hh|hh
  · left
    apply le_trans _ (mono hH hr (div_pos ht hH) hh)
    rw [blend hH ht,mul_comm J]
    apply mul_le_mul_of_nonneg_left _ hH.le
    linarith only [(div_le_iff₀ hr').mp he]
  right
  apply (le_div_iff₀ hy).mpr
  have he:J*T=1/4:=by unfold T;field_simp
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hH).mp hh) hj.le,he,hD]

def B (r H D y:ℝ):=K r H y-y-D/y
theorem rate (hy:0<y) (D:ℝ):
    HasDerivAt (B r H D) ((r*K r H y-y+D/y)/y) y:=by
  have he:=(Real.hasDerivAt_rpow_const (p:=r) (.inl hy.ne')).const_mul (H^(2-2*r))
  refine (((he.div_const 2).fun_sub (hasDerivAt_id' y)).fun_sub
    ((hasDerivAt_const y D).fun_div (hasDerivAt_id' y) hy.ne')).congr_deriv ?_
  rw [K,Real.rpow_sub hy,Real.rpow_one]
  field_simp;ring
end Wing
end Chambers.Sct.Jump.Wire
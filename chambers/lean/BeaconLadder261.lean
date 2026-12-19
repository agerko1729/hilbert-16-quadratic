import BeaconKernel261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
def step (F:ℝ→ℝ):ℕ→ℝ→ℝ
  | 0=>F
  | n+1=>deriv (step F n)
def Form (F:ℝ→ℝ):=∀ y>0,AnalyticAt ℝ F y
theorem Form.dd (hw:Form w) (A:ℝ):Form (dd w A):=fun _ hy=>rate_dd (hw _ hy)
theorem Form.life (hw:Form w) (n:ℕ):Form (step w n):=by
  induction n with
  | zero=>exact hw
  | succ n hn=>exact fun _ hy=>(hn _ hy).deriv
theorem Form.der (hw:Form w) (n:ℕ) (hy:0<y):HasDerivAt (step w n) (step w (n+1) y) y:=
  (hw.life n y hy).differentiableAt.hasDerivAt
theorem identity (w:ℝ→ℝ) (x y:ℝ):(y-x)*dd w x y=w y-w x:=by
  rcases eq_or_ne y x with rfl|hn
  · simp
  rw [dd_eq hn,mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]
theorem rates (hw:Form w) (n:ℕ) (hy:0<y):
    (n+1:ℝ)*step (dd w A) n y +(y-A)*step (dd w A) (n+1) y=step w (n+1) y:=by
  have ha:=hw.dd A
  induction n generalizing y with
  | zero=>
    have hd:=((hasDerivAt_id' y).sub_const A).fun_mul (ha.der 0 hy)
    have he:=hd.unique ((hw.der 0 hy).sub_const (w A) |>.congr_of_eventuallyEq (Eventually.of_forall fun z=>identity w A z))
    simpa using he
  | succ n hn=>
    have hd:=((ha.der n hy).const_mul (n+1:ℝ)).fun_add
      (((hasDerivAt_id' y).sub_const A).fun_mul (ha.der (n+1) hy))
    have he:=hd.unique ((hw.der (n+1) hy).congr_of_eventuallyEq ((eventually_gt_nhds hy).mono fun _ hh=>hn hh))
    push_cast
    linear_combination he
theorem inherit_sign (hw:Form w) (n:ℕ) (hx:0<x) (hy:0<y)
    (hh:∀ z>0,0<s*step w (n+1) z):0<s*step (dd w x) n y:=by
  let m (t:ℝ):=x+t*(y-x)
  let g (t:ℝ):=s*(t^(n+1)*step (dd w x) n (m t))
  have hp (t:ℝ) (ht:t∈Icc 0 1):0<m t:=by
    unfold m;rcases le_total x y with h|h
    · nlinarith only [hx,mul_nonneg ht.1 (sub_nonneg.mpr h)]
    nlinarith only [hy,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  have hg (t:ℝ) (ht:t∈Icc 0 1):HasDerivAt g (t^n*(s*step w (n+1) (m t))) t:=by
    have hm:HasDerivAt m (y-x) t:=by simpa [m] using (((hasDerivAt_id' t).mul_const (y-x)).const_add x)
    have hd:=(((hasDerivAt_id' t).fun_pow (n+1)).fun_mul (((hw.dd x).der n (hp t ht)).comp t hm)).const_mul s
    refine hd.congr_deriv ?_
    rw [←rates (A:=x) hw n (hp t ht)]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Function.comp_apply,pow_succ]
    unfold m;ring
  have hu:StrictMonoOn g (Icc 0 1):=by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) (fun t ht=>(hg t ht).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    rw [(hg t (Ioo_subset_Icc_self ht)).deriv]
    exact mul_pos (pow_pos ht.1 _) (hh _ (hp t (Ioo_subset_Icc_self ht)))
  simpa [g,m] using hu (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

end Chambers.Rock.Beacon

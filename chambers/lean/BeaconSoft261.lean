import BeaconBank261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
theorem bank_le_ray (hq:-(1:ℝ)≤q) (hv:q<0) (hy:0<y):bank y≤ray q y:=by
  rcases le_total y 1 with h|h
  · exact (bank_lt hy).le.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy h hv.le)
  have hh:=Real.rpow_le_rpow_of_exponent_le h hq
  rw [Real.rpow_neg_one] at hh
  exact (show bank y≤y⁻¹ by simpa only [bank,one_div] using inv_anti₀ hy (by linarith:y≤1+y)).trans hh
theorem bank_le (hq:-(1:ℝ)≤q) (hv:q<0) (hy:0<y) (n:ℕ):bank y^(n+1)≤ray (q-n) y:=by
  induction n with
  | zero=>simpa using bank_le_ray hq hv hy
  | succ n hn=>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,←sub_sub,cut_ray hy,div_eq_mul_inv]
    exact mul_le_mul hn (by simpa only [bank,one_div] using inv_anti₀ hy (by linarith:y≤1+y))
      (bank_pos hy).le (Real.rpow_nonneg hy.le _)
def soft (q s t y:ℝ):= -s*ray q y+(-t)*discard q y
theorem soft_rise (hl:-(1/2)<q) (hq:q<0) (hs:0<s) (ht:0≤t) (hg:6*t<s*(-q)):Rise (soft q s t):=by
  have hr:Form (ray q):=fun _ hy=>ray_reg hy
  have hk:Form (discard q):=discard_eq.symm ▸ bed_form
  refine ⟨fun y hy=>(analyticAt_const.mul (hr y hy)).add (analyticAt_const.mul (hk y hy)),fun y hy=>?_⟩
  have hb:0<bank y:=bank_pos hy
  have hp:0≤t*(1+2*q):=mul_nonneg ht (by linarith)
  have h₁:t*(1+2*q)≤t:=by nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht hq.le]
  have hA:2*(t*(1+2*q))<s*(q*(q-1)):=by nlinarith only [h₁,hg,ht,mul_nonneg hs.le (sq_nonneg q)]
  have hB:6*(t*(1+2*q))<s*(-q*(q-1)*(q-2)):=by
    nlinarith only [h₁,hg,mul_pos (mul_pos hs (neg_pos.mpr hq)) (show 0<(q-1)*(q-2)-1 by nlinarith [sq_nonneg q])]
  have hs' (n:ℕ):0<ray (q-n) y:=Real.rpow_pos_of_pos hy _
  have hm (n:ℕ):t*(1+2*q)*bank y^(n+1)≤t*(1+2*q)*ray (q-n) y:=
    mul_le_mul_of_nonneg_left (bank_le (by linarith) hq hy n) hp
  have hh (n:ℕ):step (soft q s t) n y= -s*(factor q n*ray (q-n) y)+(-t)*step (bed 0 (-(1+2*q)) 1) n y:=by
    unfold soft
    rw [step_pair hr hk n hy,step_ray _ _ hy,discard_eq]
  constructor
  · rw [hh,two hy]
    have hy' :=mul_lt_mul_of_pos_right hA (hs' 2)
    have hv:=hm 2
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,factor,Nat.cast_one,Nat.cast_zero,sub_zero,one_mul] at *
    nlinarith only [hy',hv,mul_nonneg ht (pow_pos hb 4).le]
  rw [hh,three hy]
  have hy':=mul_lt_mul_of_pos_right hB (hs' 3)
  have hv:=hm 3
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,factor,Nat.cast_one,Nat.cast_zero,sub_zero,one_mul] at *
  nlinarith only [hy',hv,mul_nonneg ht (pow_pos hb 5).le]

end Chambers.Rock.Beacon

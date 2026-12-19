import BeaconTrend261
import BeaconSpecial261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
def bank (y:ℝ):=1/(1+y)
def bed (a b c y:ℝ):=a+b*bank y+c*(bank y)^2
theorem bank_pos (hy:0<y):0<bank y:=by unfold bank;positivity
theorem bank_lt (hy:0<y):bank y<1:=(div_lt_one (by linarith)).mpr (by linarith)
theorem bank_form:Form bank:=by
  intro y hy;exact analyticAt_const.div (analyticAt_const.add analyticAt_id) (by positivity)
theorem rate_bank (hy:0<y):HasDerivAt bank (-bank y^2) y:=by
  refine ((hasDerivAt_const y (1:ℝ)).fun_div ((hasDerivAt_id' y).const_add 1) (by positivity)).congr_deriv ?_
  unfold bank;field_simp;ring
variable {b c:ℝ}
theorem bed_form:Form (bed s b c):=fun _ hy=>(analyticAt_const.add (analyticAt_const.mul (bank_form _ hy))).add
  (analyticAt_const.mul ((bank_form _ hy).pow 2))
theorem one (hy:0<y):step (bed s b c) 1 y= -b*bank y^2-2*c*bank y^3:=by
  have hd:=((((rate_bank hy).const_mul b).const_add s).fun_add (((rate_bank hy).fun_pow 2).const_mul c))
  change deriv (fun z=>s+b*bank z+c*(bank z)^2) y=_
  rw [hd.deriv];ring
theorem two (hy:0<y):step (bed s b c) 2 y=2*b*bank y^3+6*c*bank y^4:=by
  have he:step (bed s b c) 1=ᶠ[𝓝 y] fun z=> -b*bank z^2-2*c*bank z^3:=(eventually_gt_nhds hy).mono fun _ h=>one h
  have hd:=(((rate_bank hy).fun_pow 2).const_mul (-b)).fun_sub (((rate_bank hy).fun_pow 3).const_mul (2*c))
  rw [step,he.deriv_eq,hd.deriv];ring
theorem three (hy:0<y):step (bed s b c) 3 y= -6*b*bank y^4-24*c*bank y^5:=by
  have he:step (bed s b c) 2=ᶠ[𝓝 y] fun z=>2*b*bank z^3+6*c*bank z^4:=(eventually_gt_nhds hy).mono fun _ h=>two h
  have hd:=(((rate_bank hy).fun_pow 3).const_mul (2*b)).fun_add (((rate_bank hy).fun_pow 4).const_mul (6*c))
  rw [step,he.deriv_eq,hd.deriv];ring
theorem hill_eq:hill q y=bed (-q) (1+q) (-1) y:=by simp [hill,bed,bank,div_eq_mul_inv,inv_pow];ring
theorem discard_eq:discard q=bed 0 (-(1+2*q)) 1:=by
  funext y;simp [discard,bed,bank,div_eq_mul_inv,inv_pow];ring
theorem hill_pos (hq:q<0) (hy:0<y):0<hill q y:=by
  rw [hill_eq,bed]
  linarith only [mul_pos (sub_pos.mpr (bank_lt hy)) (sub_pos.mpr (hq.trans (bank_pos hy)))]
theorem hill_cap (hq:-(1/2)<q) (hy:0<y):hill q y≤1:=by
  rw [hill_eq,bed]
  linarith only [sq_nonneg (bank y),mul_le_mul_of_nonneg_left (bank_lt hy).le (show 0≤1+q by linarith)]
theorem fall_bank:Decay 6 bank:=by
  have he:bank=bed 0 1 0:=by funext y;simp [bed]
  refine ⟨⟨bank_form,fun y hy=>?_,fun y hy=>?_⟩,fun y hy=>bank_pos (by linarith)⟩
  · change step bank 1 y<0
    rw [he,one (by linarith)];have :=bank_pos (y:=y) (by linarith)
    simp;positivity
  change 0<step bank 2 y
  rw [he,two (by linarith)];have :=bank_pos (y:=y) (by linarith)
  simp;positivity
theorem fall_hill (hq:-(1/2)<q) (hh:q<0) (hs:0<s):Decay 6 (fun y=>hill q y+s):=by
  have he:(fun y=>hill q y+s)=bed (s-q) (1+q) (-1):=by funext y;rw [hill_eq];unfold bed;ring
  have hj (y:ℝ) (hy:6<y):3*bank y<1+q:=by
    have hb:bank y<1/6:=(div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    linarith
  constructor
  · rw [he]
    refine ⟨bed_form,fun y hy=>?_,fun y hy=>?_⟩
    · change step (bed (s-q) (1+q) (-1)) 1 y<0
      have hb:=bank_pos (y:=y) (by linarith)
      rw [one (by linarith)]
      nlinarith only [mul_pos (sq_pos_of_pos hb) (show 0<1+q-2*bank y by linarith [hj _ hy])]
    change 0<step (bed (s-q) (1+q) (-1)) 2 y
    have hb:=bank_pos (y:=y) (by linarith)
    rw [two (by linarith)]
    nlinarith only [mul_pos (pow_pos hb 3) (sub_pos.mpr (hj _ hy))]
  exact fun y hy=>add_pos (hill_pos hh (by linarith)) hs

end Chambers.Rock.Beacon

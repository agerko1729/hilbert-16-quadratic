import BeaconBank261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
def down (q y:ℝ):= -ray q y
theorem down_shape (hq:q<0):Shape 1 (down q):=by
  have ha:=ray_shape (s:= -(1/2)) (hq.trans zero_lt_one) (mul_pos_of_neg_of_neg (by norm_num) hq)
  have he:(fun z=> -(1/2)*ray q z+(-(1/2))*ray q z)=down q:=by funext y;unfold down;ring
  exact he ▸ ha.pair ha
theorem curve_down (hq:q<0) (hl:0<l):Decay 0 (dd (down q) l):=by
  have h₁:=down_shape hq
  refine ⟨h₁.rise.incline hl,fun y hy=>?_⟩
  have hz:=inherit_sign (s:=1) h₁.1 0 hl hy (fun z hz=>by simpa using h₁.2 0 z hz)
  simpa [step] using hz
def carry (q l:ℝ):= -q*ray q l*bank l
def lift (q s l y:ℝ):=dd (down q) l y*(hill q y+s)+carry q l*bank y
def shadeUp (q s l y:ℝ):=shadow q (ray q l) y-s*ray q y
theorem carry_pos (hq:q<0) (hl:0<l):0<carry q l:=
  mul_pos (mul_pos (neg_pos.mpr hq) (Real.rpow_pos_of_pos hl _)) (bank_pos hl)
theorem lift_id (hl:0<l) (hy:0<y):
    shadeUp q s l y=shadeUp q s l l+(y-l)*lift q s l y:=by
  unfold lift
  rw [mul_add,←mul_assoc,identity]
  unfold shadeUp shadow shade hill discard carry bank down
  field_simp;ring
theorem lift_curve (hv:-(1/2)<q) (hq:q<0) (hs:0<s) (hl:0<l):Decay 6 (lift q s l):=by
  have hx:=curve_down hq hl
  have hx':Decay 6 (dd (down q) l):=⟨⟨hx.1.fit,fun y hy=>hx.1.d _ (by linarith),fun y hy=>hx.1.dd _ (by linarith)⟩,
    fun y hy=>hx.2 _ (by linarith)⟩
  exact (hx'.mul (fall_hill hv hq hs) (by norm_num)).sum fall_bank (by norm_num) (carry_pos hq hl)
theorem lift_high (hv:-(1/2)<q) (hq:q<0) (hl:0<l) (hy:0<y):
    lift q s l y≤dd (down q) l y*(1+s)+ray q l/y:=by
  unfold lift
  refine add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hill_cap hv hy]) ((curve_down hq hl).2 _ hy).le) ?_
  have hr:0<ray q l:=Real.rpow_pos_of_pos hl _
  have ha:carry q l≤ray q l:=by
    unfold carry
    linarith only [mul_le_mul_of_nonneg_left (bank_lt hl).le (mul_pos (neg_pos.mpr hq) hr).le,
      mul_le_mul_of_nonneg_right (by linarith: -q≤1) hr.le]
  rw [div_eq_mul_inv]
  exact mul_le_mul ha (by simpa only [bank,one_div] using inv_anti₀ hy (by linarith:y≤1+y)) (bank_pos hy).le hr.le
theorem lift_low (hq:q<0) (hl:0<l) (hs:0<s) (hy:y∈Ioc 0 6):
    carry q l/7≤lift q s l y ∧ dd (down q) l 6*s≤lift q s l y:=by
  have hb:1/7≤bank y:=(div_le_div_iff₀ (by norm_num) (by linarith only [hy.1])).mpr (by linarith only [hy.2])
  have ht:=curve_down hq hl
  have hd:= (ht.1.falls le_rfl).antitoneOn hy.1 (by norm_num: (0:ℝ)<6) hy.2
  have h₁:=mul_le_mul_of_nonneg_left hb (carry_pos hq hl).le
  have h₂:=mul_le_mul hd (show s≤hill q y+s by linarith only [hill_pos hq hy.1]) hs.le (ht.2 _ hy.1).le
  unfold lift
  have ha:=mul_pos (carry_pos hq hl) (bank_pos hy.1)
  have hz:=mul_pos (ht.2 _ (by norm_num:(0:ℝ)<6)) hs
  constructor <;> linarith only [h₁,h₂,ha,hz]

end Chambers.Rock.Beacon

import DuplexLimit261

/-! Keep the two damping roots fixed. Decrease the leading
vertical coefficient along a strictly negative horizontal
drive, also allowing a nonnegative increase of the constant. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
open FourCycles.One.Stable (Drive)
variable {p : Params} {w : Plane}

def deadline (p : Params) := diff p / (1+p.A)
def margin (p : Params) := p.R p.A/(1+deadline p)
def motor (p : Params) : Drive := ⟨1,-2*p.A,p.A^2+margin p⟩
def slide (p : Params) (w : Plane) : Params :=
  (motor p).shift (rise p (p.j+w.2)) (-w.1)
def sheet (p : Params) : Set Plane := Icc 0 (deadline p) ×ˢ Ici 0
def F (p : Params) (w : Plane) := model (slide p w)
theorem field_cont (p : Params) : Continuous (F p) := by
  unfold F;dsimp only [model,asRaw,Offset.Raw.make,slide,Drive.shift,rise];fun_prop
theorem coeff_cont (p : Params) : Continuous (fun w => FourCycles.Flow.coefficients (slide p w).field) := by
  dsimp only [FourCycles.Flow.coefficients,Params.field,slide,Drive.shift,rise];fun_prop
theorem bias (p : Params) (x : ℝ) : (motor p).eval x=(x-p.A)^2+margin p := by
  simp [motor,Drive.eval];ring
theorem start (p : Params) : slide p 0=p := by simp [slide]
theorem rate_slide (p : Params) (w : Plane) (y : ℝ) :
    (slide p w).R y=p.R y+w.2-w.1*((y-p.A)^2+margin p) := by
  rw [slide,Drive.shifted_R,grow,bias];ring
theorem delta_slide (h : Bay p) (w : Plane) :
    diff (slide p w)=(1+p.A)*(deadline p-w.1) := by
  have hp : 1+p.A≠0 := by linarith only [h.A]
  unfold deadline diff
  rw [show (slide p w).A=p.A from rfl,rate_slide,rate_slide]
  field_simp;ring
theorem bump (p : Params) (w : Plane) (y : ℝ) :
    slide p (w.1,w.2+y)=rise (slide p w) ((slide p w).j+y) := by
  simp only [slide,rise,Drive.shift];congr 1;ring
theorem step_t (p : Params) (w : Plane) (y : ℝ) :
    slide p (w.1+y,w.2)=(motor p).shift (slide p w) (-y) := by
  simp only [slide,rise,Drive.shift];congr 1 <;> ring

structure Start (p : Params) : Prop extends Hub p where
  bias : 0<diff p
  regular : model p∈U
  lost : ¬Reached p
theorem Start.long (h : Start p) : 0<deadline p := div_pos h.bias (add_pos zero_lt_one h.A)
theorem Start.pos (h : Start p) : 0<margin p := div_pos h.toHub.front (add_pos zero_lt_one h.long)
theorem Start.drive (h : Start p) (x : ℝ) : 0<(motor p).eval x := by
  rw [Two.bias];exact add_pos_of_nonneg_of_pos (sq_nonneg _) h.pos
theorem Start.slide (h : Start p) (hw : w∈sheet p) : Bay (Two.slide p w) := by
  refine ⟨h.q,h.k,h.A,?_⟩
  change 1+4*p.k*(p.C+ -w.1*1)<0
  linarith only [h.gap,mul_nonneg h.k.le hw.1.1]
theorem Start.level (h : Start p) (hw : w∈sheet p) :
    w.2<(Two.slide p w).R (Two.slide p w).A := by
  change w.2<(Two.slide p w).R p.A
  rw [rate_slide]
  have he : margin p*(1+deadline p)=p.R p.A := div_mul_cancel₀ _ (add_pos zero_lt_one h.long).ne'
  linarith only [he,h.pos,mul_le_mul_of_nonneg_right hw.1.2 h.pos.le]
theorem Start.side (h : Start p) (hw : w∈sheet p) : 0≤diff (Two.slide p w) := by
  rw [delta_slide h.toHub.toBay]
  exact mul_nonneg (add_pos zero_lt_one h.A).le (sub_nonneg.mpr hw.1.2)

theorem Neutral.not_valid (u : Neutral p) : model p∉U := by
  intro he
  apply nonneutral he
  apply (Return.neutral_iff_return _).mpr
  rw [spec]
  exact ⟨_,_,_,u.back,u.slope⟩

end Chambers.Fence.Two

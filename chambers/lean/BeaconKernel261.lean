import BeaconClose261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
def ray (q y:ℝ):=y^q
theorem ray_reg (hy:0<y):AnalyticAt ℝ (ray q) y:=by
  have h:AnalyticAt ℝ (fun x:ℝ=>Real.exp (Real.log x*q)) y:=((analyticAt_log hy).mul analyticAt_const).rexp
  apply h.congr
  filter_upwards [eventually_gt_nhds hy] with x hx
  exact (Real.rpow_def_of_pos hx q).symm
def dd (F:ℝ→ℝ) (A y:ℝ):=dslope F A y
theorem rate_dd (h:AnalyticAt ℝ w y):AnalyticAt ℝ (dd w A) y:=by
  rcases eq_or_ne y A with rfl|hn
  · obtain ⟨s,hs⟩:=h
    exact ⟨_,hs.has_fpower_series_dslope_fslope⟩
  have hr:AnalyticAt ℝ (fun x=>(w x-w A)/(x-A)) y:=(h.sub analyticAt_const).div
    (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hn)
  apply hr.congr
  filter_upwards [eventually_ne_nhds hn] with x hx
  rw [dd,dslope_of_ne _ hx,slope_def_field]
theorem dd_eq (hn:y≠A):dd w A y=(w y-w A)/(y-A):=by rw [dd,dslope_of_ne _ hn,slope_def_field]
theorem dd_same:dd w A A=deriv w A:=by simp [dd]
def plain (p:Params) (y:ℝ):=(1-p.q)*p.C*ray (1+p.q) y+
  p.q*(1+p.q)*p.t^2*((p.A-1)*ray p.q y+p.A*ray (p.q-1) y)
def active (q A y:ℝ):=A*dd (dd (ray (1+q)) A) A y+q*dd (ray (1+q)) A y
def hill (q y:ℝ):= -q+(1+q)/(1+y)-1/(1+y)^2
def shade (q y:ℝ):= -ray q y*hill q y
def first (p:Params) (y:ℝ):=plain p y+p.α*active p.q p.A y+p.β*shade p.q y
theorem rate_ray (hy:0<y):HasDerivAt (ray q) (q*ray (q-1) y) y:=Real.hasDerivAt_rpow_const (.inl hy.ne')
theorem join_ray (hy:0<y):ray (1+q) y=y*ray q y:=by
  unfold ray
  rw [Real.rpow_add hy,Real.rpow_one]
theorem cut_ray (hy:0<y):ray (q-1) y=ray q y/y:=Real.rpow_sub_one hy.ne' _
theorem pair_ray (hy:0<y):G q y*ray (1+q) y=y:=by
  rw [G,ray,←Real.rpow_add hy,show -q+(1+q)=1 by ring,Real.rpow_one]
theorem reg_first (p:Params) (y:ℝ) (hy:0<y):ContinuousAt (first p) y:=by
  have h₁:ContinuousAt (ray (1+p.q)) y:=(ray_reg hy).continuousAt
  have h₂:ContinuousAt (ray p.q) y:=(ray_reg hy).continuousAt
  have h₃:ContinuousAt (ray (p.q-1)) y:=(ray_reg hy).continuousAt
  have h₄:AnalyticAt ℝ (dd (ray (1+p.q)) p.A) y:=rate_dd (ray_reg hy)
  have h₅:ContinuousAt (dd (dd (ray (1+p.q)) p.A) p.A) y:=(rate_dd h₄).continuousAt
  have h₆:=h₄.continuousAt
  unfold first plain active shade hill;fun_prop (disch:=positivity)
theorem analytic_value (hA:0<A) (ha:y≠A):
    active q A y+ray (1+q) A*cap q A y=ray (1+q) y*(A/(y-A)^2+q/(y-A)):=by
  unfold active cap
  rw [dd_eq ha,dd_eq ha,dd_same,(rate_ray hA).deriv,join_ray hA,show 1+q-1=q by ring]
  have hn:=sub_ne_zero.mpr ha
  field_simp;ring
theorem analytic_first (hA:0<p.A) (hy:0<y) (ha:y≠p.A):
    first p y+p.α*ray (1+p.q) p.A*cap p.q p.A y=ray (1+p.q) y*U p y:=by
  have he:=analytic_value (q:=p.q) hA ha
  unfold first
  rw [show plain p y+p.α*active p.q p.A y+p.β*shade p.q y+p.α*ray (1+p.q) p.A*cap p.q p.A y=
    plain p y+p.α*(active p.q p.A y+ray (1+p.q) p.A*cap p.q p.A y)+p.β*shade p.q y by ring,he]
  unfold U plain shade hill
  rw [cut_ray hy,join_ray hy]
  have hn:=sub_ne_zero.mpr ha
  field_simp;ring
def unit (p:Params) (hp:Range p):Test p where
  T:=fun _=>1
  flag:=0
  η:=p.α*ray (1+p.q) p.A
  kernel:=first p
  move y _:=by rw [zero_mul];exact hasDerivAt_const y _
  center:=by linear_combination p.α*pair_ray (q:=p.q) hp.apos
  id y hy ha:=by
    rw [analytic_first hp.apos hy ha]
    have hk:G p.q y =r p.q y*ray (1+p.q) y:=by
      have hd:0<G p.q y:=Real.rpow_pos_of_pos hy _
      apply mul_left_cancel₀ hd.ne'
      linear_combination powG (q:=p.q) hy -r p.q y*pair_ray (q:=p.q) hy
    rw [hk];ring
  cont:=reg_first p

end Chambers.Rock.Beacon

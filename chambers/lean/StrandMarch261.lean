import StrandPanel261

/-! Project the complete spherical flow to
    the affine plane, retaining its clock. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand.March
open Chambers.Lift
variable {f:Coeff} {x y:Plane} {t:ℝ}
def drive (f:Coeff) (x:Plane):=(Solution.complete f (up_disk x)).choose
@[simp] theorem start (f:Coeff) (x:Plane):drive f x 0=up x:=(Solution.complete f (up_disk x)).choose_spec.1
theorem solution (f:Coeff) (x:Plane):Solution f (drive f x):=(Solution.complete f (up_disk x)).choose_spec.2
theorem moving (he:vel f x≠0):Trajectory f (drive f x):=by
  refine (solution _ _).trajectory (s:=0) ?_
  rw [start]
  intro e
  have hh:=(finite_zero (Wheel.up_pos x).ne' e).2
  rw [affine_up] at hh
  exact he hh
theorem fixed (he:vel f x=0):drive f x=fun _=>up x:=by
  have hz:HasDerivAt (fun _:ℝ=>x) (vel f x) 0:=by rw [he];exact hasDerivAt_const _ _
  have hh:speed x • compact f (up x)=0:=(up_rate (f:=f) hz).unique (hasDerivAt_const _ _)
  have h:compact f (drive f x 0)=0:=by rw [start];exact (smul_eq_zero.mp hh).resolve_left (speed_pos _).ne'
  simpa only [start] using (solution _ _).const_of_zero h
theorem positive (f:Coeff) (x:Plane) (t:ℝ):0<(drive f x t).2:=by
  by_cases he:vel f x=0
  · rw [fixed he];exact Wheel.up_pos x
  exact (moving he).height_pos (s:=0) (by rw [start];exact Wheel.up_pos x) t
def go (f:Coeff) (x:Plane) (t:ℝ):=affine (drive f x t)
@[simp] theorem zero (f:Coeff) (x:Plane):go f x 0=x:=by simp [go]
@[simp] theorem up_go (f:Coeff) (x:Plane) (t:ℝ):up (go f x t)=drive f x t:=up_affine ((solution f x).mem t) (positive ..)
def rate (x:Plane):=(up x).2
theorem ode (f:Coeff) (x:Plane) (t:ℝ):HasDerivAt (go f x) (rate (go f x t) • vel f (go f x t)) t:=by
  by_cases he:vel f x=0
  · have h:go f x=fun _=>x:=by funext u;simp only [go,fixed he,affine_up]
    simp only [h,he,smul_zero];exact hasDerivAt_const _ _
  rw [rate,up_go];exact (moving he).affine_rate (positive f x t).ne'
theorem arrive {ι:Type*} {l:Ultrafilter ι} {A:ι→Coeff} {X:ι→Plane} {T:ι→ℝ}
    (ha:Tendsto A l (𝓝 f)) (hx:Tendsto X l (𝓝 x)) (ht:Tendsto T l (𝓝 t)) :
    Tendsto (fun i=>go (A i) (X i) (T i)) l (𝓝 (go f x t)):=by
  have hz:∀ᶠ i in (l:Filter ι),Solution (A i) (drive (A i) (X i)):=.of_forall fun _=>solution ..
  obtain ⟨z,hh,he⟩:=Solution.extract hz ha
  have he':z 0=up x:=tendsto_nhds_unique (he 0)
    (((continuous_up.tendsto _).comp hx).congr' (.of_forall fun _=>(start ..).symm))
  rw [hh.unique (solution f x) (he'.trans (start ..).symm)] at he
  exact (Wheel.chart_cont (positive f x t)).tendsto.comp (Solution.moving_time hz ha ht (he t))
theorem regular:Continuous (fun w:(Coeff×Plane)×ℝ=>go w.1.1 w.1.2 w.2):=by
  apply continuous_iff_continuousAt.mpr
  intro w s hs
  change ∀ᶠ b:(Coeff×Plane)×ℝ in 𝓝 w,go b.1.1 b.1.2 b.2∈s
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  exact arrive (continuousAt_fst.fst.tendsto.mono_left hl) (continuousAt_fst.snd.tendsto.mono_left hl)
    (continuousAt_snd.tendsto.mono_left hl) hs

theorem later (f:Coeff) (x:Plane) (s t:ℝ):go f (go f x s) t=go f x (t+s):=by
  have he:drive f (go f x s) 0=drive f x (0+s):=by simp
  exact congrArg affine (congrFun ((solution ..).unique ((solution f x).shift s) he) t)
theorem back (f:Coeff) (x:Plane) (t:ℝ):go (-f) x t=go f x (-t):=by
  have he:drive (-f) x 0=drive f x (-0):=by simp
  have hy:=Limit.reverse_solution (solution f x)
  rw [neg_one_smul] at hy
  exact congrArg affine (congrFun ((solution ..).unique hy he) t)
theorem cycle {s:ℝ} (hm:vel f x≠0) (ht:0<t) (hs:0<s) (he:go f x t=go (-f) x s):
    (field f).PeriodicOrbit (range (go f x)):=by
  have hg:=moving hm
  rw [back] at he
  have hh:drive f x t=drive f x (-s):=by rw [←up_go,←up_go,he]
  obtain ⟨T,hT⟩:=hg.first_period (sub_pos.mpr ((neg_neg_of_pos hs).trans ht)) (by simpa using hg.period_of_hit hh 0)
  exact hT.projects
end Chambers.Strand.March
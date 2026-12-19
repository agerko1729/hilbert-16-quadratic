import AscendValeRates261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

namespace Scalar
variable {A u x y k i : ℝ} {T : ℝ→ℝ}

open scoped ContDiff
def air (k y : ℝ) := Real.exp (k*Real.log y)
def channel (A k : ℝ) (T : ℝ→ℝ) (y : ℝ) := ∫ t in A..y,T t / air k t

theorem air_D (hy : 0<y) : HasDerivAt (air k) (k/y*air k y) y := by
  unfold air
  convert ((Real.hasDerivAt_log hy.ne').const_mul k).exp using 1;ring

theorem air_pos (k y : ℝ) : 0<air k y := Real.exp_pos _
theorem air_C (hy : 0<y) : ContDiffAt ℝ 2 (air k) y := by
  unfold air;fun_prop (disch:=positivity)

theorem channel_start : channel A k T A=0 := by simp [channel]
theorem channel_D (hA : 0<A) (hT : ∀ y,0<y→ ContDiffAt ℝ 2 T y) (hy : 0<y) :
    HasDerivAt (channel A k T) (T y/air k y) y := by
  have he (x : ℝ) (hx : 0<x) : ContinuousAt (fun x => T x/air k x) x :=
    (hT x hx).continuousAt.div (air_C hx).continuousAt (air_pos k x).ne'
  have hc : ContinuousOn (fun x => T x/air k x) (Ioi 0) :=
    fun x hx=>(he x hx).continuousWithinAt
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    exact hc.mono fun _ h=>(lt_min hA hy).trans_le h.1
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc y hy
  · exact he y hy

theorem channel_C (hA : 0<A) (hT : ∀ y,0<y→ ContDiffAt ℝ 2 T y) (hy : 0<y) :
    ContDiffAt ℝ 2 (channel A k T) y := by
  have hd (x : ℝ) (hx : x∈Ioi 0) := channel_D (k:=k) hA hT hx
  have hc : ContDiffOn ℝ (1+1) (channel A k T) (Ioi 0) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx=>(hd x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have hh : ContDiffOn ℝ 1 (fun x => T x/air k x) (Ioi 0) :=
      fun x hx=>(((hT _ hx).div (air_C hx) (air_pos k x).ne').of_le (by norm_num)).contDiffWithinAt
    exact hh.congr fun x hx=>(hd x hx).deriv
  simpa only [one_add_one_eq_two] using hc.contDiffAt (Ioi_mem_nhds hy)

theorem stream_up {v : ℝ→ℝ} (h : ∀ y, 0<y → HasDerivAt v (T y) y)
    (hx : 0<x) (hy : x<y) (hs : ∀ z∈Ioo x y,0<T z) : v x<v y := by
  have ho : StrictMonoOn v (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x y)
      (fun z hz=>(h z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro z hz
    rw [(h z (hx.trans hz.1)).deriv]
    exact hs z hz
  exact ho ⟨le_rfl,hy.le⟩ ⟨hy.le,le_rfl⟩ hy

theorem stream_down {v : ℝ→ℝ} (h : ∀ y, 0<y → HasDerivAt v (T y) y)
    (hx : 0<x) (hy : x<y) (hs : ∀ z∈Ioo x y,T z<0) : v y<v x :=
  neg_lt_neg_iff.mp (stream_up (v:= -v) (T:= -T) (fun _ hy=>(h _ hy).neg) hx hy (fun _ hz=>neg_pos.mpr (hs _ hz)))

end Scalar
end Chambers.Ascend.Basin.Vale

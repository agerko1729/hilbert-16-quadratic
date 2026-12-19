import AscendBasinForever261
import RockModes261
/-! An outer repeller and an inner hyperbolic orbit exclude
a circuit wherever a small radial tilt retains the two-orbit bound. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Turn
open FourCycles Confinement
variable {p : Coeff} {r : ℝ} {K : Set Plane}

structure DoubleGuard (p : Coeff) where
  l : ℝ
  r : ℝ
  lr : l<r
  low : l∈hits (field p) 0
  high : r∈hits (field p) 0
  up : deriv (Confinement.delta (field p) 0) l≠0
  rise : 0<deriv (Confinement.delta (field p) 0) r
  hor : (field p).T (1,0)=0
  good : (0:Plane)∈(field p).good
  strong : (field p).trace 0≠0

theorem DoubleGuard.near (t : DoubleGuard p) :
    ∀ᶠ d in 𝓝 (0:ℝ), (0:Plane)∈(tilted p d).good ∧ (tilted p d).trace 0≠0 := by
  have hu : Continuous (fun d => tr (Wheel.bias p d) 0) :=
    Zeros.tr_continuous.comp ((Wheel.bias_cont p).prodMk continuous_const)
  have hv : Continuous (fun d => 4*det (Wheel.bias p d) 0) :=
    continuous_const.mul (Zeros.det_continuous.comp ((Wheel.bias_cont p).prodMk continuous_const))
  have ht : tr (Wheel.bias p 0) 0≠0 := by rw [Wheel.bias_zero,←field_trace];exact t.strong
  have hd : (tr (Wheel.bias p 0) 0)^2<4*det (Wheel.bias p 0) 0 := by
    rw [Wheel.bias_zero,←field_trace,←field_det];exact t.good.2
  filter_upwards [hu.continuousAt.eventually_ne ht,(hu.pow 2).continuousAt.eventually_lt hv.continuousAt hd]
    with d ht hd
  have hz : vel p 0=0 := (field_eval ..).symm.trans t.good.1
  exact ⟨⟨anchored hz d,by simpa [tilted,field_trace,field_det] using hd⟩,
    by simpa [tilted,field_trace] using ht⟩

theorem DoubleGuard.excludes (t : DoubleGuard p) (h : Wheel.Guard p K) (hs : Wheel.Separate p K)
    (hB:∀ᶠ d in 𝓝 (0:ℝ),((tilted p d).nest 0).encard≤2)
    (hf : ∀ᶠ d in 𝓝 (0:ℝ),(zeros (Wheel.bias p d)).Finite) : False := by
  have hp : 0<det p 0 := (good_det t.good).trans_eq (field_det ..)
  obtain ⟨hl,hb⟩ := drives h hs hp t.good t.hor t.high
  obtain ⟨a,ha,h₁,ha',_⟩ := track h.base t.low t.up
  obtain ⟨g,hg,h₃,hg',hv⟩ := track h.base t.high t.rise.ne'
  have hlaunch : ContinuousAt (fun d => launch 0 (g d)) 0 := by
    have hj := hg.continuousAt;unfold launch;fun_prop
  rw [←h₃] at hl
  have H : ∀ᶠ d in 𝓝 (0:ℝ), a d<g d ∧ a d∈hits (tilted p d) 0 ∧
      g d∈hits (tilted p d) 0 ∧ launch 0 (g d)∈Wheel.inner K ∧
      ((tilted p d).nest 0).encard≤2 ∧ (zeros (Wheel.bias p d)).Finite ∧ (0:Plane)∈(tilted p d).good ∧ (tilted p d).trace 0≠0 := by
    filter_upwards [ha.continuousAt.eventually_lt hg.continuousAt (by rw [h₁,h₃];exact t.lr),ha',hg',
      hlaunch.eventually_mem ((Wheel.inner_open h.finiteSize.isClosed).mem_nhds hl),hB,hf,t.near] with d hl h₁ h₃ hu hb hv hw
    exact ⟨hl,h₁,h₃,hu,hb,hv,hw⟩
  have hneg : Tendsto (fun d : ℝ => -d) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  have hdbl : Tendsto (fun d : ℝ => -2*d) (𝓝 0) (𝓝 0) := by simpa using hneg.const_mul 2
  obtain ⟨d,hd,hh,hu,hv⟩ := (eventually_mem_nhdsWithin.and
    (((hneg.eventually H).and ((hdbl.eventually H).and (twice hg (hv t.rise hb)))).filter_mono
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  obtain ⟨h₁,h₃,h₅,_,hc,hf,hh,ht⟩ := hh
  obtain ⟨_,_,hx,hy,_,_,hu,_⟩ := hu
  have hp := (good_det hu).trans_eq (field_det (Wheel.bias p (-2*d)) _)
  obtain ⟨u,hw,hlt⟩ := annular h hd hp hf hx hy (axis t.hor _)
  have hz: g (-d)<u:=(hv hd).trans_le hlt
  have he:({a (-d),g (-d),u}:Set ℝ).encard≤2:=
    (encard_le_encard (insert_subset h₃ (pair_subset h₅ hw))).trans ((hit_count hh (axis t.hor _) ht).trans hc)
  rw [encard_insert_of_notMem (by simp [h₁.ne,(h₁.trans hz).ne]),encard_pair hz.ne] at he
  norm_num at he
end Chambers.Ascend.Basin.Turn

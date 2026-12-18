import AscendBasinSpin261
import AscendBasinEnclose261

/-! A saturated nest whose exterior orbit strictly repels
cannot be surrounded by a compact directed network. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Turn
open FourCycles Confinement
variable {p : Coeff} {r : ℝ} {K : Set Plane}

structure Saturated (p : Coeff) where
  l : ℝ
  c : ℝ
  r : ℝ
  lc : l<c
  cr : c<r
  low : l∈hits (field p) 0
  mid : c∈hits (field p) 0
  high : r∈hits (field p) 0
  up : deriv (Confinement.delta (field p) 0) l≠0
  down : deriv (Confinement.delta (field p) 0) c≠0
  rise : 0<deriv (Confinement.delta (field p) 0) r
  hor : (field p).T (1,0)=0
  good : (0:Plane)∈(field p).good
  strong : (field p).trace 0≠0

theorem Saturated.near (t : Saturated p) :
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

theorem twice {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) (hb : deriv a 0<0) :
    ∀ᶠ d in 𝓝 (0:ℝ), 0<d → a (-d)<a (-2*d) := by
  obtain ⟨l,r,hx,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ha.eventually_analyticAt.and (ha.deriv.continuousAt.eventually_mem (Iio_mem_nhds hb)))
  have hv : StrictAntiOn a (Ioo l r) := strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun _ hx => (hu hx).1.continuousAt.continuousWithinAt)
    (fun _ hx => (hu (interior_subset hx)).2)
  filter_upwards [show ∀ᶠ d in 𝓝 (0:ℝ),d< -(l/2) from Iio_mem_nhds (by linarith [hx.1])] with d hd hp
  exact hv ⟨by linarith,by linarith [hx.2]⟩ ⟨by linarith,by linarith [hx.2]⟩ (by linarith)

theorem Saturated.excludes (t : Saturated p) (h : Wheel.Guard p K) (hs : Wheel.Separate p K)
    (hf : ∀ᶠ d in 𝓝 (0:ℝ),(zeros (Wheel.bias p d)).Finite) : False := by
  have hp : 0<det p 0 := (good_det t.good).trans_eq (field_det ..)
  obtain ⟨hl,hb⟩ := drives h hs hp t.good t.hor t.high
  obtain ⟨a,ha,h₁,ha',_⟩ := track h.base t.low t.up
  obtain ⟨b,hc,h₂,hb',_⟩ := track h.base t.mid t.down
  obtain ⟨g,hg,h₃,hg',hv⟩ := track h.base t.high t.rise.ne'
  have hlaunch : ContinuousAt (fun d => launch 0 (g d)) 0 := by
    have hj := hg.continuousAt;unfold launch;fun_prop
  rw [←h₃] at hl
  have H : ∀ᶠ d in 𝓝 (0:ℝ), a d<b d ∧ b d<g d ∧ a d∈hits (tilted p d) 0 ∧
      b d∈hits (tilted p d) 0 ∧ g d∈hits (tilted p d) 0 ∧ launch 0 (g d)∈Wheel.inner K ∧
      (zeros (Wheel.bias p d)).Finite ∧ (0:Plane)∈(tilted p d).good ∧ (tilted p d).trace 0≠0 := by
    filter_upwards [ha.continuousAt.eventually_lt hc.continuousAt (by rw [h₁,h₂];exact t.lc),
      hc.continuousAt.eventually_lt hg.continuousAt (by rw [h₂,h₃];exact t.cr),ha',hb',hg',
      hlaunch.eventually_mem ((Wheel.inner_open h.finiteSize.isClosed).mem_nhds hl),hf,t.near] with d hl hm h₁ h₂ h₃ hu hv hw
    exact ⟨hl,hm,h₁,h₂,h₃,hu,hv,hw⟩
  have hneg : Tendsto (fun d : ℝ => -d) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  have hdbl : Tendsto (fun d : ℝ => -2*d) (𝓝 0) (𝓝 0) := by simpa using hneg.const_mul 2
  obtain ⟨d,hd,hh,hu,hv⟩ := (eventually_mem_nhdsWithin.and
    (((hneg.eventually H).and ((hdbl.eventually H).and (twice hg (hv t.rise hb)))).filter_mono
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_,hf,hh,ht⟩ := hh
  obtain ⟨_,_,_,_,hx,hy,_,hu,_⟩ := hu
  have hp := (good_det hu).trans_eq (field_det (Wheel.bias p (-2*d)) _)
  obtain ⟨u,hw,hlt⟩ := annular h hd hp hf hx hy (axis t.hor _)
  exact no_four_hits hh (axis t.hor _) ht h₃ h₄ h₅ hw h₁ h₂ ((hv hd).trans_le hlt)
end Chambers.Ascend.Basin.Turn

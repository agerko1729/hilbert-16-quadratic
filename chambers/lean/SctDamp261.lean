import SctGap261
import FourCycles.DoublePositive

/-! Continuous normalization of a tipped two-root damping polynomial. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open FourCycles (DoubleParams)
open FourCycles.Perko.Chart
namespace Damp
variable (p : DoubleParams)

def rad (t : ℝ) := (p.K-1)^2+4*t*p.K
def lo (t : ℝ) := (1+p.K-Real.sqrt (rad p t))/(2*(1-t))
def hi (t : ℝ) := (1+p.K+Real.sqrt (rad p t))/(2*(1-t))
def base (t : ℝ) : DoubleParams :=
  ⟨p.q,p.C/(-1+t)^2,hi p t/lo p t,p.e/((-1+t)^2*lo p t),
    (p.j+t*(p.K/(1+2*p.q)))/((-1+t)*lo p t)^2⟩

theorem lo_cont : ContinuousAt (lo p) 0 := by
  unfold lo rad; fun_prop (disch:=norm_num)
theorem hi_cont : ContinuousAt (hi p) 0 := by
  unfold hi rad; fun_prop (disch:=norm_num)

variable {p} (h : p.regular)
include h
theorem lo_zero : lo p 0=1 := by
  simp [lo,rad,Real.sqrt_sq (sub_nonneg.mpr h.1.le)];ring
theorem hi_zero : hi p 0=p.K := by
  simp [hi,rad,Real.sqrt_sq (sub_nonneg.mpr h.1.le)];ring
theorem base_eq : base p 0=p := by
  simp [base,lo_zero h,hi_zero h]

theorem roots : ∀ᶠ t in 𝓝 (0:ℝ), ∃ w : (p.chart.tipped t).BothRoots,
    w.r=lo p t ∧ w.s=hi p t ∧ w.params=base p t ∧ w.params.regular := by
  have hd : Continuous (rad p) := by unfold rad;fun_prop
  have hD : 0<rad p 0 := by simp [rad];exact sq_pos_of_pos (sub_pos.mpr h.1)
  have hl : 0<lo p 0 := by rw [lo_zero h];norm_num
  have hr : lo p 0<hi p 0 := by rw [lo_zero h,hi_zero h];exact h.1
  filter_upwards [hd.continuousAt.eventually_const_lt hD,(lo_cont p).eventually_const_lt hl,
    (lo_cont p).eventually_lt (hi_cont p) hr,Iio_mem_nhds (by norm_num : (0:ℝ)<1)] with t hD hl hr ht
  change t<1 at ht
  have hn : 1-t≠0 := (sub_pos.mpr ht).ne'
  have hs : 1+p.K= -(-1+t)*(lo p t+hi p t) := by unfold lo hi;field_simp;ring
  have hp : (1+2*p.q)*(p.K/(1+2*p.q))= -(-1+t)*lo p t*hi p t := by
    rw [mul_div_cancel₀ _ h.2.2.2.2,show -(-1+t)=1-t by ring]
    have hv := Real.sq_sqrt hD.le
    unfold lo hi
    field_simp
    unfold rad at hv ⊢
    linear_combination hv
  let w : (p.chart.tipped t).BothRoots :=
    ⟨_,_,hl,hr,by change -1+t≠0;linarith only [ht],hs,hp⟩
  exact ⟨w,rfl,rfl,rfl,(one_lt_div hl).mpr hr,h.2⟩

theorem LV : ContinuousAt (fun t => (base p t).L) 0 ∧ ContinuousAt (fun t => (base p t).V) 0 := by
  have h₁ := lo_cont p
  have h₂ := hi_cont p
  have hl : lo p 0≠0 := by rw [lo_zero h];norm_num
  have hK : (base p 0).K≠0 := by rw [base_eq h];exact (zero_lt_one.trans h.1).ne'
  have hK' : (base p 0).K-1≠0 := by rw [base_eq h];exact (sub_pos.mpr h.1).ne'
  have hq := h.2.2.2.2
  have hc : ContinuousAt (fun t => (base p t).C) 0 := by unfold base;fun_prop (disch:=norm_num)
  have hk : ContinuousAt (fun t => (base p t).K) 0 := h₂.div h₁ hl
  have he : ContinuousAt (fun t => (base p t).e) 0 := by unfold base;fun_prop (disch:=simp [hl])
  have hj : ContinuousAt (fun t => (base p t).j) 0 := by unfold base;fun_prop (disch:=simp [hl])
  have hh : ContinuousAt (fun t => (base p t).q) 0 := continuousAt_const
  have hn : 1+2*(base p 0).q≠0 := hq
  constructor
  · unfold DoubleParams.L;fun_prop (disch:=simp [hn])
  dsimp only [DoubleParams.V,DoubleParams.R,DoubleParams.chart,FourCycles.Perko.Chart.R,
    FourCycles.Perko.Chart.field,FourCycles.Poly.eval]
  fun_prop (disch:=assumption)

end Damp
end Chambers.Sct

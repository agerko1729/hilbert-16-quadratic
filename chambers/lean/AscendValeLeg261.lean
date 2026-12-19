import AscendValePress261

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

open RootsChart
theorem first_limit {F v : ℝ → ℝ} {k : ℝ} (h : HasDerivAt F k 0) (hz : F 0=0)
    (hv : ContinuousAt v 0) (he : ∀ᶠ t in 𝓝[>] (0:ℝ), F t=t*v t) : k=v 0 := by
  apply tendsto_nhds_unique h.tendsto_slope_zero_right
  apply (hv.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he,self_mem_nhdsWithin] with t ht hh
  simp only [zero_add,hz,sub_zero,smul_eq_mul,ht]
  have : 0<t := hh
  field_simp

theorem leg {f : Patch → Sites 3} {i : Fin 3} {x : Patch} {v : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f x) (hx : f x=0) {q : ℝ → Patch} (hq : DifferentiableAt ℝ q 0) (ho : q 0=x)
    (hv : ContinuousAt v 0) (he : v 0≠0)
    (hu : ∀ᶠ t in 𝓝[>] (0:ℝ),f (q t) i=t*v t ∧ ∀ j < i,f (q t) j=0) : Pivot (fderiv ℝ f x) i := by
  have hh := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hq.hasDerivAt ho.symm
  have hm (j : Fin 3) : HasDerivAt (fun t=> f (q t) j) (fderiv ℝ f x (deriv q 0) j) 0 :=
    (hasDerivAt_pi.mp hh) j
  have hz (j : Fin 3) : f (q 0) j=0 := by rw [ho,hx];rfl
  refine ⟨deriv q 0,(first_limit (hm i) (hz i) hv (hu.mono fun _ h=>h.1)).trans_ne he,?_⟩
  intro j hj
  exact first_limit (hm j) (hz j) (continuousAt_const (y:=(0:ℝ))) (hu.mono (fun t h=>by simpa using h.2 j hj))

def curveJet (p : Params) (w : Base) (t : ℝ) := mold p (t • w)
theorem start_jet (h : Mark p) (hs : Septic p) (w : Base) : curveJet p w 0=code p := by
  simp [curveJet,mold_base h hs.1]
theorem smooth_jet (h : Mark p) (hs : Septic p) (w : Base) : AnalyticAt ℝ (curveJet p w) 0 := by
  have hv : AnalyticAt ℝ (fun t : ℝ => t • w) 0 := by apply ContDiffAt.analyticAt;fun_prop
  exact (mold_reg h.toArea.toIndex (lip h hs.1)).comp_of_eq hv (zero_smul ..)
theorem route (h : Mark p) (hs : Septic p) (w : Base) :
    Tendsto (curveJet p w) (𝓝 0) (𝓝 (code p)) := by
  rw [←start_jet h hs w];exact (smooth_jet h hs w).continuousAt.tendsto
theorem jets (h : Mark p) (hs : Septic p) (w : Base) (hw : 0≤w.2.1) (hv : 0≤w.2.2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),let q:=form (curveJet p w t)
      Mark q ∧ Shelf.grade q=t*w.2.2 ∧ Focused.strength q=5+(1+2*p.q)*(t*w.2.1) := by
  have hg : Tendsto (fun t : ℝ=> t • w) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ=> t • w) by fun_prop).tendsto 0
  filter_upwards [(hg.eventually (mold_marks h hs.1)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  rw [hs.2] at ht
  exact ht (mul_nonneg hp.le hw) (mul_nonneg hp.le hv)

end Chambers.Ascend.Basin.Vale

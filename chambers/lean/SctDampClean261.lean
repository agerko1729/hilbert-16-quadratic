import SctClean261
import SctDamp261
import FourCycles.BelowTwo
import FourCycles.BelowReturn

/-! Robustness excludes all neutral contacts in both two-root
    positive-score tests. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open FourCycles (DoubleParams)
open Perturb (coefficients)
variable {m : Plane}

theorem strong {c : RChart} (ht : c.field.trace m≠0) :
    ∀ᶠ t in 𝓝 (0:ℝ), (c.tipped t).field.trace m≠0 := by
  have ha : Continuous (fun t => (c.tipped t).field.trace m) := by
    unfold FourCycles.Perko.Chart.tipped FourCycles.Perko.Chart.field FourCycles.Field.trace
      FourCycles.Poly.dx FourCycles.Poly.dy
    fun_prop
  exact ha.continuousAt.eventually_ne (by simpa using ht)

namespace Damp
variable {p : DoubleParams}

theorem mid_bound (h : p.regular) (hq : 0<p.q) (hk : p.q<1)
    (hy : 0<m.2) (ht : p.field.trace m≠0) : nearBound p.chart m := by
  filter_upwards [roots h,strong ht] with t hw ht
  obtain ⟨w,_,_,_,hw⟩ := hw
  refine ⟨ht,?_⟩
  rw [w.change.nest_count]
  apply w.params.positive_count hw hq hk
  · rw [w.ordinate];exact div_pos hy w.hr
  rw [w.trace]
  exact div_ne_zero ht (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne')

theorem below_bound (h : p.regular) (hq : 1<p.q) (hL : 0<p.L) (hV : 0<p.V)
    (hy : 0<m.2) (hk : m.2<1) (ht : p.field.trace m≠0) : nearBound p.chart m := by
  have hlo := (lo_cont p).eventually_const_lt (show m.2 < lo p 0 by rwa [lo_zero h])
  have hl := (LV h).1.eventually_const_lt (show 0<(base p 0).L by rwa [base_eq h])
  have hv := (LV h).2.eventually_const_lt (show 0<(base p 0).V by rwa [base_eq h])
  filter_upwards [roots h,strong ht,hlo,hl,hv] with t hw ht hlo hl hv
  obtain ⟨w,hr,_,he,hp⟩ := hw
  refine ⟨ht,?_⟩
  rw [w.change.nest_count]
  have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
  have hk' : (w.change.map m).2<1 := by rw [w.ordinate,div_lt_one w.hr,hr];exact hlo
  have ht' := DoubleParams.Below.count hp hq (he.symm ▸ hl) (he.symm ▸ hv) hy' hk'
  apply (ENat.lt_add_one_iff (by simp : (2:ℕ∞) ≠ ⊤)).mp
  exact lt_of_not_ge ht'

theorem mid_clean (h : p.regular) (hq : 0<p.q) (hk : p.q<1) (hl : 0<p.L)
    (he : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m≠0)
    (hr : Tests.Robust (coefficients p.field) m) : Tests.Clean p.field m := by
  refine clean_fold (mid_bound h hq hk hy ht) (by norm_num : (-1:ℝ)≠0) ?_ he hy hr
  intro x hx hh hd
  rw [neg_one_mul,neg_neg_iff_pos]
  exact DoubleParams.positive_neutral h hq hk hl he hy hx hh hd

theorem below_clean (h : p.regular) (hq : 1<p.q) (hl : 0<p.L) (hv : 0<p.V)
    (he : p.field.eval m=0) (hy : 0<m.2) (hk : m.2<1) (ht : p.field.trace m≠0)
    (hr : Tests.Robust (coefficients p.field) m) : Tests.Clean p.field m := by
  refine clean_fold (below_bound h hq hl hv hy hk ht) one_ne_zero ?_ he hy hr
  intro x hx hh hd
  rw [one_mul]
  exact DoubleParams.below_neutral h hq hl hv.le he hy hk hx hh hd

end Damp
end Chambers.Sct

import FractionCompare261
import OffsetNest261

/-! Strict force separation in the two wings of a weak mark.
We use the continuous extension at the damping root; the bare
quotient in the chart can have the wrong value there. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Fraction
open FourCycles (DoubleParams)
open FourCycles.DoubleParams (Graph)
open Chambers.Line (Flight Wings)
variable {p : DoubleParams} {x y t m : ℝ} {g : Graph p m}

def force (p : DoubleParams) (y : ℝ) := p.γ*p.F y - p.S y*(p.L/p.k - p.V/(y-p.K))
def lift (v : Flight g x y) (t : ℝ) := force p (v.u t)

namespace Shape
variable (h : Shape p)
include h

theorem cont (hy : 0 < y) : ContinuousAt (force p) y := by
  have he := (sub_pos.mpr (h.toShape.away hy)).ne'
  have hs := (p.S_deriv hy).continuousAt
  have hf := (p.F_deriv_offset h.opp hy).continuousAt
  unfold force; fun_prop

theorem value (hy : 0 < y) (hn : y ≠ 1) : force p y = -p.D y := by
  rw [p.D_eq_offset h.opp hy.ne' hn (h.toShape.away hy).ne',h.zero,zero_div,sub_zero,force]
  ring

theorem inside (v : Flight g x y) (ht : t ∈ Ioo 0 v.h) : lift v t = v.Q t := by
  have hp := g.lp.trans (v.interior ht).1
  have hn : v.u t ≠ 1 := by
    intro he; have hc := v.away t ht; simp [he,DoubleParams.A] at hc
  rw [lift,h.value hp hn,Graph.Track.Q,neg_one_mul]

theorem dlift (v : Flight g x y) (ht : t ∈ Ioo 0 v.h) :
    HasDerivAt (lift v) (p.slope (v.u t)) t := by
  apply (h.toShape.dQ v ht).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact h.inside v hs

theorem separation (u : Wings g) (ht : t ∈ Ioo 0 (min u.L.h u.R.h)) :
    0 < p.V*(u.R.Q t - u.L.Q t) := by
  let f := fun s => p.V*(lift u.R s-lift u.L s)
  have hm : StrictMonoOn f (Icc 0 t) := by
    have hc (a b) (v : Flight g a b) (he : t < v.h) : ContinuousOn (lift v) (Icc 0 t) := by
      intro s hs
      have hu := v.uc.mono (Icc_subset_Icc_right he.le)
      have hp : 0 < v.u s := by
        rcases hs.1.eq_or_lt with rfl|hp
        · rw [v.initial]; norm_num
        exact g.lp.trans (v.interior ⟨hp,hs.2.trans_lt he⟩).1
      exact (h.cont hp).comp_continuousWithinAt (hu _ hs)
    have hl := hc _ _ u.L (lt_min_iff.mp ht.2).1
    have hr := hc _ _ u.R (lt_min_iff.mp ht.2).2
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul (hr.sub hl))
    rw [interior_Icc]
    intro s hs
    have hs' : s ∈ Ioo 0 (min u.L.h u.R.h) := ⟨hs.1,hs.2.trans ht.2⟩
    have h₁ : s ∈ Ioo 0 u.L.h := ⟨hs.1,(lt_min_iff.mp hs'.2).1⟩
    have h₂ : s ∈ Ioo 0 u.R.h := ⟨hs.1,(lt_min_iff.mp hs'.2).2⟩
    have hd := ((h.dlift u.R h₂).sub (h.dlift u.L h₁)).const_mul p.V
    change 0 < deriv f s
    rw [show deriv f s = _ from hd.deriv]
    exact h.strict (g.lp.trans (u.L.in_pair h₁).1) (u.L.in_pair h₁).2 (u.R.in_pair h₂).1
      (u.L.match_F u.R (by norm_num) (Ioo_subset_Icc_self hs'))
  have hx := hm (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
  have h₀ : f 0=0 := by simp [f,lift,u.R.initial,u.L.initial]
  rw [h₀] at hx
  unfold f at hx
  rwa [h.inside u.L ⟨ht.1,(lt_min_iff.mp ht.2).1⟩,h.inside u.R ⟨ht.1,(lt_min_iff.mp ht.2).2⟩] at hx

theorem no_graph (g : Graph p m) : False := by
  obtain ⟨u⟩ := h.toShape.wings g
  rcases lt_or_gt_of_ne h.residue with hv|hv
  · obtain ⟨t,ht,he⟩ := u.L.not_ordered u.R (by norm_num) (by rw [u.right,g.Wh])
    exact (h.separation u ht).not_ge (mul_nonpos_of_nonpos_of_nonneg hv.le (sub_nonneg.mpr he))
  obtain ⟨t,ht,he⟩ := u.R.not_ordered u.L (by norm_num) (by rw [u.left,g.Wl])
  rw [min_comm] at ht
  exact (h.separation u ht).not_ge (mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr he))

theorem no_loop {m : FourCycles.Plane} (L : FourCycles.Loop p.chart.field)
    (hm : FourCycles.Surrounds (Set.range L.z) m) (he : p.chart.field.eval m = 0) (hp : 0 < m.2) : False := by
  obtain ⟨s⟩ := FourCycles.Perko.Chart.frame.nonempty_span L p.chart.hor_T
  obtain ⟨g,_⟩ := p.graph_of_offset h.opp L s (Offset.above L hm hp) hm he
  exact h.no_graph g

end Shape
end Chambers.Fraction

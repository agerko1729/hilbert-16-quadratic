import SctClean261
import AscendIndefinite261

/-! Upper sources in the indefinite saddle chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open FourCycles (DoubleParams Loop Surrounds Params)
open Chambers.Affine
open Perturb (coefficients)
open Tests (Ceiling)
variable {m : Plane} {c : RChart} {G : Set Plane}

def raw (c : RChart) : Offset.Raw := ⟨c.q,c.B,c.C,c.d,c.e,c.j,c.g⟩
theorem spec (c : RChart) : field (raw c).make=c.field := Tests.spec (raw c)
theorem coeff (c : RChart) : (raw c).make=coefficients c.field :=
  (Perturb.coefficients_field _).symm.trans (congrArg _ (spec c))

structure Range (c : RChart) : Prop where
  pos : 0<c.q
  small : c.q<1
  top : 0<c.C
  base : 0<c.g

namespace Range
variable (h : Range c)
include h

theorem pos_roots (hb : 0<c.B) : Nonempty c.Roots :=
  Tests.roots (p:=raw c) (mul_pos (mul_pos hb (by change 0<1+2*c.q;linarith only [h.pos])) h.base)

theorem indefinite (w : c.Roots) : w.params.indefinite :=
  ⟨div_pos w.hr w.hs,div_pos h.top (sq_pos_of_ne_zero w.B_ne),h.pos,h.small⟩

theorem neg_roots (hb : c.B<0) (hy : 0<m.2)
    (hg : c.field.PeriodicOrbit G) (hs : Surrounds G m) : Nonempty c.BothRoots := by
  obtain ⟨z,hz,hz',⟨T,hT,hper⟩,e⟩ := hg
  let L : Loop c.field := ⟨z,hz,hz',T,hT,hper⟩
  have hl : ∀ t, 0 < (L.z t).2 := by
    rcases FourCycles.Perko.Chart.half_plane L with hl|hl
    · exact hl
    obtain ⟨s,hs⟩ := (FourCycles.Perko.Chart.frame.surrounds_level
      (show Surrounds (range L.z) m from e.symm ▸ hs)).2
    simp only [FourCycles.Perko.Chart.height] at hs
    exact ((hl s).not_gt (hy.trans hs)).elim
  exact FourCycles.Perko.Chart.positive_pair L hl hb (mul_pos (by linarith only [h.pos]) h.base)

theorem reg (w : c.BothRoots) : w.params.regular :=
  ⟨(one_lt_div w.hr).mpr w.hrs,h.pos.ne',h.small.ne,by change c.q≠ -1;linarith only [h.pos],w.P_ne⟩

theorem score (w : c.BothRoots) : 0<w.params.L := by
  have hq := h.pos
  have hk := sub_pos.mpr h.small
  have hc := h.top
  have hb := w.B_ne
  change 0<(1-c.q)*(c.C/c.B^2)+c.q*(1+c.q)/(1+2*c.q)^2
  positivity

theorem ceiling (hb : c.B≠0) (hy : 0<m.2) (ht : 0<c.field.trace m) : Ceiling c.field m := by
  unfold Ceiling
  rcases lt_or_gt_of_ne hb with hb|hb
  · by_cases hh : (c.field.nest m).Nonempty
    swap;rw [not_nonempty_iff_eq_empty.mp hh];simp
    obtain ⟨G,hG⟩ := hh
    obtain ⟨w⟩ := h.neg_roots hb hy hG.1.1 hG.2.2
    rw [w.change.nest_count]
    apply w.params.positive_count (h.reg w) h.pos h.small
    · rw [w.ordinate];exact div_pos hy w.hr
    rw [w.trace];exact div_ne_zero ht.ne' (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne')
  obtain ⟨w⟩ := h.pos_roots hb
  rw [w.change.nest_count]
  apply ChamberInputs.indefinite_count (h.indefinite w) (Tests.Roots.mot w hy)
  rw [Tests.Roots.scalar];exact mul_pos (inv_pos.mpr (mul_pos hb w.hs)) ht

theorem near (hb : c.B≠0) (hy : 0<m.2) (ht : 0<c.field.trace m) : nearBound c m := by
  have ha : Continuous (fun t => (c.tipped t).field.trace m) := by
    unfold FourCycles.Perko.Chart.tipped FourCycles.Perko.Chart.field FourCycles.Field.trace
      FourCycles.Poly.dx FourCycles.Poly.dy
    fun_prop
  have hc : Continuous (fun t => (c.tipped t).B) := by unfold FourCycles.Perko.Chart.tipped;fun_prop
  have hv := ha.continuousAt.eventually_const_lt (show 0<(c.tipped 0).field.trace m by simpa using ht)
  filter_upwards [hv,hc.continuousAt.eventually_ne (show (c.tipped 0).B≠0 by simpa using hb)] with t ht hb
  exact ⟨ht.ne', (show Range (c.tipped t) from ⟨h.pos,h.small,h.top,h.base⟩).ceiling hb hy ht⟩

end Range
end Chambers.Sct

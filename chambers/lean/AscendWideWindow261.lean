import AscendWideEnds261
import AscendWideGeometry261
import AscendGain261
import AscendRise261

/-! The exterior sign near a positive limiting radius, and the
middle slope of the limiting return. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles One.Stable Motion
variable {p : Params} {E : ℝ} {h : WideLast p E} {a : Base → Plane} {x : ℝ}

abbrev D (h : WideLast p E) (a : Base → Plane) := gapD h.chart a
theorem d_eq (h : WideLast p E) (a : Base → Plane) (v : Base) :
    (fun t => h.D a (t,v))=Confinement.delta (fit p v).field (a v) := rfl
theorem upper (h : WideLast p E) : 0<h.src.2 := h.range.pos.trans_le h.above
theorem trace_eq (h : WideLast p E) : h.chart.field.trace h.src=h.chart.h h.src.2 :=
  Params.mark_trace h.range.hp h.upper h.zero
theorem tr_nonneg (h : WideLast p E) : 0≤h.chart.field.trace h.src := by
  rw [h.trace_eq,Params.h]
  have h₁ : 0≤h.src.2-h.chart.A := sub_nonneg.mpr h.above
  have h₂ := h.upper
  positivity

theorem physical (ha : a h.u=h.src) (hs : AnalyticAt ℝ a h.u)
    (hr : Confinement.HasRay h.chart.field h.src x) :
    AnalyticAt ℝ (h.D a) (x,h.u) ∧
      ∀ᶠ z in 𝓝 (x,h.u), Confinement.HasRay (fit p z.2).field (a z.2) z.1 := by
  have hr' : Confinement.HasRay (fit p h.u).field (a h.u) x := by rwa [ha]
  have he' : (fit p h.u).field.eval (a h.u)=0 := by rw [ha];exact h.zero
  exact regular_ray (fit_reg p).contDiffAt.analyticAt hs hr' he'

theorem returns (ha : a h.u=h.src) (hs : AnalyticAt ℝ a h.u) {L R : ℝ}
    (hr : ∀ r∈Icc L R, Confinement.HasRay h.chart.field h.src r) :
    ∀ᶠ u in 𝓝 h.u, ∀ r∈Icc L R, Confinement.HasRay (fit p u).field (a u) r := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  have hv : ContinuousAt (fun z : Base × ℝ => (z.2,z.1)) (h.u,x) := by fun_prop
  exact hv.eventually (physical ha hs (hr _ hx)).2

variable (s : h.Radii) (hp : LargerSide p) (ha : a h.u=h.src) (hs : AnalyticAt ℝ a h.u)
  (he : ∀ᶠ n in (tail:Filter ℕ), a (h.v n)=h.a n)
include s hp ha hs he

theorem Radii.mid_slopes (hm : Cross h.chart h.src s.c) :
    (∀ᶠ n in (tail:Filter ℕ), 0<col (h.D a) rad ((h.nests n).c,h.v n)) ∧
      0≤deriv (Confinement.delta h.chart.field h.src) s.c := by
  have hd := (physical ha hs hm.ray).1
  have ht := s.cc.prodMk_nhds h.near
  have hg : ∀ᶠ n in (tail:Filter ℕ), 0<col (h.D a) rad ((h.nests n).c,h.v n) := by
    filter_upwards [he,ht.eventually hd.eventually_analyticAt] with n he ha
    rw [←radial ha.differentiableAt,d_eq,he]
    exact ((h.nests n).larger_slopes (h.mirror n hp) (h.beta n)).2.1
  refine ⟨hg,?_⟩
  have hh := ge_of_tendsto ((col_reg hd rad).continuousAt.tendsto.comp ht) (hg.mono (fun _ h => h.le))
  rw [←radial hd.differentiableAt,d_eq,ha] at hh
  exact hh

theorem Radii.exterior {L R : ℝ} (hl : L<s.r) (hr : s.r<R)
    (hR : Confinement.delta h.chart.field h.src R≠0)
    (hret : ∀ r∈Icc L R, Confinement.HasRay h.chart.field h.src r) :
    ∀ᶠ u in 𝓝 h.u, Confinement.delta (fit p u).field (a u) R<0 := by
  have hc : ContinuousAt (fun u => Confinement.delta (fit p u).field (a u) R) h.u :=
    (physical ha hs (hret R ⟨(hl.trans hr).le,le_rfl⟩)).1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hv : ∀ᶠ n in (tail:Filter ℕ), Confinement.delta (fit p (h.v n)).field (a (h.v n)) R≤0 := by
    filter_upwards [h.near.eventually (returns ha hs hret),he,s.rr.eventually (Ioo_mem_nhds hl hr)]
      with n ht hh hg
    rw [hh] at ht ⊢
    exact ((h.nests n).larger_outside (h.mirror n hp) (h.beta n) hg.2 (fun r hr => ht r ⟨hg.1.le.trans hr.1,hr.2⟩)).le
  have ht := le_of_tendsto (hc.tendsto.comp h.near) hv
  exact hc.eventually_mem (Iio_mem_nhds (lt_of_le_of_ne ht (by rwa [ha])))

end Chambers.Ascend.WideLast

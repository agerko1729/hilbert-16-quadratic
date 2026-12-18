import AscendBasinRadii261
import AscendGain261
import AscendRise261

/-! The exterior sign near a positive limiting radius, and the
middle slope of the limiting return. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {m : Plane} {x R : ℝ}
theorem outside (s : Stack p m) (w : model p∈U) (ht : p.field.trace m<0) (hr : s.r<R)
    (hh : ∀ r∈Icc s.r R, HasRay p.field m r) : 0<Confinement.delta p.field m R := by
  by_contra! hn
  have h₀ : Confinement.delta p.field m s.r=0 := sub_eq_zero.mpr s.high.fix
  have ha : ∀ r∈Icc s.r R, AnalyticAt ℝ (Confinement.delta p.field m) r := fun r hz =>
    ((hh r hz).regular s.low.zero).1.sub analyticAt_id
  obtain ⟨y,hy,hz,hd⟩ := find_cross false hr ha ⟨h₀.ge,hn⟩
  rcases s.all ⟨hh y hy,hz⟩ with hv|hv|rfl
  · linarith [hy.1,s.lc,s.cr]
  · linarith [hy.1,s.cr]
  exact (slopes s w ht).2.2.not_ge hd


theorem gain (ht : p.field.trace m<0) (hm : p.field.eval m=0) (hy : 0<m.2)
    (hx : x<R) (hh : ∀ r∈Icc x R, HasRay p.field m r) (hr : 0<δ p m R)
    (hz : δ p m x=0) (hd : deriv (δ p m) x<0) :
    ∃ L I J,Waves p m L I J R := by
  let s : Cross p m x := ⟨hm,hy,hh _ ⟨le_rfl,hx.le⟩,sub_eq_zero.mp hz⟩
  obtain ⟨L,_,hL,hl,hu,he,_,hf⟩ := sink_window s ht s.ray.pos le_rfl
  have h := eventually_nhdsWithin_sign_eq_of_deriv_neg hd hz
  obtain ⟨I,hI,hi⟩ := ((show ∀ᶠ y in 𝓝[<] x,y∈Ioo L x from Ioo_mem_nhdsLT hl).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨J,hJ,hj⟩ := ((show ∀ᶠ y in 𝓝[>] x,y∈Ioo x R from Ioo_mem_nhdsGT hx).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨L,I,J,hm,hy,ht,hI.1,hI.2.trans hJ.1,hJ.2,?_,he,
    sign_eq_one_iff.mp (hi.trans (sign_pos (sub_pos.mpr hI.2))),
    sign_eq_neg_one_iff.mp (hj.trans (sign_neg (sub_neg.mpr hJ.1))),hr⟩
  intro r hg
  rcases le_total x r with h|h
  · exact hh r ⟨h,hg.2⟩
  exact hf r ⟨hL.trans_le hg.1,h.trans hu.le⟩
end Chambers.Ascend.Basin

namespace Chambers.Ascend.Basin.Peak
open FourCycles One.Stable Motion
variable {p : Params} {E : ℝ} {h : Peak p E} {a : Base → Plane} {x : ℝ}

abbrev D (h : Peak p E) (a : Base → Plane) := gapD h.chart a
theorem d_eq (h : Peak p E) (a : Base → Plane) (v : Base) :
    (fun t => h.D a (t,v))=Confinement.delta (fit p v).field (a v) := rfl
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

variable (s : h.Radii) (ha : a h.u=h.src) (hs : AnalyticAt ℝ a h.u)
  (he : ∀ᶠ n in (tail:Filter ℕ), a (h.v n)=h.a n)
include s ha hs he

theorem Radii.mid_slopes (hm : Cross h.chart h.src s.c) :
    (∀ᶠ n in (tail:Filter ℕ), col (h.D a) rad ((h.nests n).c,h.v n)<0) ∧
      deriv (Confinement.delta h.chart.field h.src) s.c≤0 := by
  have hd := (physical ha hs hm.ray).1
  have ht := s.cc.prodMk_nhds h.near
  have hg : ∀ᶠ n in (tail:Filter ℕ), col (h.D a) rad ((h.nests n).c,h.v n)<0 := by
    filter_upwards [he,ht.eventually hd.eventually_analyticAt] with n he ha
    rw [←radial ha.differentiableAt,d_eq,he]
    exact (slopes (h.nests n) (h.members n).2.2.1.target_mem (h.sink n)).2.1
  refine ⟨hg,?_⟩
  have hh := le_of_tendsto ((col_reg hd rad).continuousAt.tendsto.comp ht) (hg.mono (fun _ h => h.le))
  rw [←radial hd.differentiableAt,d_eq,ha] at hh
  exact hh

theorem Radii.exterior {L R : ℝ} (hl : L<s.r) (hr : s.r<R)
    (hR : Confinement.delta h.chart.field h.src R≠0)
    (hret : ∀ r∈Icc L R, Confinement.HasRay h.chart.field h.src r) :
    ∀ᶠ u in 𝓝 h.u, 0<Confinement.delta (fit p u).field (a u) R := by
  have hc : ContinuousAt (fun u => Confinement.delta (fit p u).field (a u) R) h.u :=
    (physical ha hs (hret R ⟨(hl.trans hr).le,le_rfl⟩)).1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hv : ∀ᶠ n in (tail:Filter ℕ), 0≤Confinement.delta (fit p (h.v n)).field (a (h.v n)) R := by
    filter_upwards [h.near.eventually (returns ha hs hret),he,s.rr.eventually (Ioo_mem_nhds hl hr)]
      with n ht hh hg
    rw [hh] at ht ⊢
    exact (outside (h.nests n) (h.members n).2.2.1.target_mem (h.sink n) hg.2 (fun r hr => ht r ⟨hg.1.le.trans hr.1,hr.2⟩)).le
  have ht := ge_of_tendsto (hc.tendsto.comp h.near) hv
  exact hc.eventually_mem (Ioi_mem_nhds (lt_of_le_of_ne ht (by rw [ha];exact hR.symm)))

end Chambers.Ascend.Basin.Peak

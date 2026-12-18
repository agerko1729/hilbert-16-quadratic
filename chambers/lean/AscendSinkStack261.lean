import AscendSinkMode261
import AscendLow261

/-! Alternating signs at the three distinct returns of a strong
upper sink. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Saddle Restoration Confinement One.Stable
variable {p : Params} {m : Plane} {x : ℝ}

theorem sink_window (h : Cross p m x) (ht : p.field.trace m<0) {u : ℝ} (hu : 0<u) (hx : u≤x) :
    ∃ L R, 0<L ∧ L<u ∧ x<R ∧ Confinement.delta p.field m L<0 ∧ Confinement.delta p.field m R≠0 ∧
      (∀ y∈Ioc 0 R, HasRay p.field m y) := by
  have hg := enclosed_good h.surrounds h.zero
  have hd := disk_return h.periodic h.surrounds h.zero (horiz p) h.ray.pos h.launch_mem
  obtain ⟨L,hL,hl⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), y∈Ioo 0 u from Ioo_mem_nhdsGT hu).and
    ((sink_sign ⟨hg,ht⟩).filter_mono nhdsWithin_le_nhds)).exists
  have hv : ∀ᶠ y in 𝓝 x, HasRay p.field m y :=
    (continuousAt_const.prodMk continuousAt_id).eventually (h.ray.family h.zero).2
  obtain ⟨r,R,hx',hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  obtain ⟨U,hU,he⟩ := ((show ∀ᶠ y in 𝓝[>] x, y∈Ioo x R from Ioo_mem_nhdsGT hx'.2).and
    ((isolated hg ht.ne h.ray.pos hd).filter_mono (nhdsGT_le_nhdsNE _))).exists
  refine ⟨L,U,hL.1,hL.2,hU.1,hl (hd L ⟨hL.1,hL.2.le.trans hx⟩),he,?_⟩
  intro y hy
  rcases le_or_gt y x with hh|hh
  · exact hd y ⟨hy.1,hh⟩
  exact hv ⟨hx'.1.trans hh,hy.2.trans_lt hU.2⟩

namespace Stack
variable (t : Stack p m)
include t
theorem sink_slopes (h : SinkMode p) (ht : p.field.trace m<0)
    (hcub : ∀ {x L R : ℝ}, HasRay p.field m x → Triple (Confinement.delta p.field m) L R x →
      0 < iteratedDeriv 3 (Confinement.delta p.field m) x) :
    0<deriv (Confinement.delta p.field m) t.l ∧ deriv (Confinement.delta p.field m) t.c<0 ∧ 0<deriv (Confinement.delta p.field m) t.r := by
  obtain ⟨L,R,hL,hl,hr,hleft,hright,hret⟩ := sink_window t.high ht t.low.ray.pos (t.lc.trans t.cr).le
  have hu : ∀ x∈Icc L R, HasRay p.field m x := fun x hx => hret x ⟨hL.trans_le hx.1,hx.2⟩
  have hc := sink_bound h ⟨t.good,ht⟩ t.low.pos hu hleft hright
    (fun _ h => hcub (hu _ (Ioo_subset_Icc_self h.1.1.1)) h)
  have a : ZeroAt (Confinement.delta p.field m) L R t.l := ⟨⟨hl,t.lc.trans (t.cr.trans hr)⟩,sub_eq_zero.mpr t.low.fix⟩
  have b : ZeroAt (Confinement.delta p.field m) L R t.c := ⟨⟨hl.trans t.lc,t.cr.trans hr⟩,sub_eq_zero.mpr t.mid.fix⟩
  have c : ZeroAt (Confinement.delta p.field m) L R t.r := ⟨⟨b.1.1.trans t.cr,hr⟩,sub_eq_zero.mpr t.high.fix⟩
  have he : ¬(deriv (Confinement.delta p.field m) t.l=0 ∨ deriv (Confinement.delta p.field m) t.c=0 ∨ deriv (Confinement.delta p.field m) t.r=0) :=
    fun hh => hc (.inr (.inl ⟨t.l,t.c,t.r,t.lc,t.cr,a,b,c,hh⟩))
  push Not at he
  have hf : ∀ x∈Icc L R, AnalyticAt ℝ (Confinement.delta p.field m) x := fun x hx =>
    ((hu x hx).regular t.low.zero).1.sub analyticAt_id
  have hi {x : ℝ} (hx : x∈Icc L R) (hz : Confinement.delta p.field m x=0) := t.all ⟨hu x hx,hz⟩
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross true hl
    (fun _ hx => hf _ ⟨hx.1,hx.2.trans a.1.2.le⟩) ⟨hleft.le,a.2.ge⟩
  have hex : x=t.l := by
    rcases hi ⟨hx.1,hx.2.trans a.1.2.le⟩ hzx with hh|hh|hh <;> linarith [hx.2,t.lc,t.cr]
  subst x
  have ha := lt_of_le_of_ne hdx he.1.symm
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross false t.lc
    (fun _ hx => hf _ ⟨hl.le.trans hx.1,hx.2.trans b.1.2.le⟩) ⟨a.2.ge,b.2.le⟩
  have hex : x=t.c := by
    rcases hi ⟨hl.le.trans hx.1,hx.2.trans b.1.2.le⟩ hzx with hh|hh|hh
    · exact (ha.not_ge (hh ▸ hdx)).elim
    · exact hh
    linarith [hx.2,t.cr]
  subst x
  have hb := lt_of_le_of_ne hdx he.2.1
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross true t.cr
    (fun _ hx => hf _ ⟨b.1.1.le.trans hx.1,hx.2.trans hr.le⟩) ⟨b.2.le,c.2.ge⟩
  have hex : x=t.r := by
    rcases hi ⟨b.1.1.le.trans hx.1,hx.2.trans hr.le⟩ hzx with hh|hh|hh
    · linarith [hx.1,t.lc]
    · exact (hb.not_ge (hh ▸ hdx)).elim
    exact hh
  subst x
  exact ⟨ha,hb,lt_of_le_of_ne hdx he.2.2.symm⟩

theorem medium_slopes (h : p.indefinite) (ha : p.admissible) (he : p.nonexceptional) :
    0<deriv (Confinement.delta p.field m) t.l ∧ deriv (Confinement.delta p.field m) t.c<0 ∧ 0<deriv (Confinement.delta p.field m) t.r := by
  have ht := (t.indefinite_sink h).1
  exact t.sink_slopes (.inl ha) ht (fun hy hh => sink_cubic ha he ⟨t.good,ht⟩ t.low.pos hy hh)
end Stack
end Chambers.Ascend

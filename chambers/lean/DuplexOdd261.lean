import DuplexRim261

/-! Local constancy of a section parity through multiple
returns, as long as the inner mark remains a sink. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Parity
open Offset (Raw)
variable {p : Raw} {f : Coeff} {m n : Plane} {L R L' R' r : ℝ}

def Odd (f : Coeff) (m : Plane) := ∃L R, Band f m L R ∧ 0<mapD f m R

theorem Odd.live (h : Odd f m) : (hits f m).Nonempty := by
  obtain ⟨a,b,h,hb⟩ := h
  obtain ⟨x,hx,hz⟩ := intermediate_value_Ioo h.order.le h.cont ⟨h.inner,hb⟩
  exact ⟨x,h.rays _ (Ioo_subset_Icc_self hx),hz⟩

theorem Band.agree (h : Band f m L R) : Odd f m ↔ 0<mapD f m R := by
  refine ⟨fun ho => lt_of_not_ge (fun hn => ?_),fun hh => ⟨_,_,h,hh⟩⟩
  obtain ⟨r,hr⟩ := ho.live
  obtain ⟨a,b,k,hb⟩ := ho
  have hh := h.full hr
  have hk := k.full hr
  rcases le_total R b with he|he
  · have hi : Icc R b⊆Icc a b := Icc_subset_Icc (hk.1.trans hh.2).le le_rfl
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc he (k.cont.mono hi) ⟨hn,hb.le⟩
    exact (h.full ⟨k.rays _ (hi hx),hz⟩).2.not_ge hx.1
  have hi : Icc b R⊆Icc L R := Icc_subset_Icc (hh.1.trans hk.2).le le_rfl
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' he (h.cont.mono hi) ⟨hn,hb.le⟩
  exact (k.full ⟨h.rays _ (hi hx),hz⟩).2.not_ge hx.1

theorem stable (h : Ends p m n) (ht : tr p.make m<0) :
    ∀ᶠ g in 𝓝 p.make, vel g m=0 → (Odd g m ↔ Odd p.make m) := by
  by_cases he : (hits p.make m).Nonempty
  · obtain ⟨L,R,hb⟩ := band h ht he
    filter_upwards [hb.near h ht.ne] with g hg hz
    exact (hg hz).1.agree.trans ((hg hz).2.trans hb.agree.symm)
  filter_upwards [trap h ht.ne isOpen_empty (fun r hr => (he ⟨r,hr⟩).elim)] with g hg hz
  refine iff_of_false (fun hh => ?_) (fun hh => he hh.live)
  obtain ⟨r,hr⟩ := hh.live
  exact hg hz hr

theorem single (h : Ends p m n) (ht : tr p.make m<0) (hf : p.make∈U)
    (hs : ((field p.make).nest m).encard=1) : Odd p.make m := by
  have hk : (hits p.make m).Nonempty := by
    obtain ⟨G,hG⟩ := encard_pos.mp (hs.symm ▸ (show (0:ℕ∞)<1 by norm_num))
    exact (carries h).mp (carries_iff.mpr ⟨G,hG.1.1,hG.2.2⟩)
  obtain ⟨L,R,b⟩ := band h ht hk
  obtain ⟨r,hr⟩ := hk
  have ha := (Ascend.hit_count (good h hr) (horiz p) ((field_trace _ _).trans_ne ht.ne)).trans_eq hs
  have hu := encard_le_one_iff_subsingleton.mp ha
  apply b.agree.mpr
  by_contra! he
  have hn := he.lt_of_ne b.out
  have hmax : IsLocalMax (mapD p.make m) r := by
    filter_upwards [Icc_mem_nhds (b.full hr).1 (b.full hr).2] with x hx
    change mapD p.make m x ≤ mapD p.make m r
    rw [show mapD p.make m r=0 from hr.2]
    by_contra! hg
    obtain ⟨a,ha,ha'⟩ := intermediate_value_Ioo hx.1 (b.cont.mono (Icc_subset_Icc le_rfl hx.2)) ⟨b.inner,hg⟩
    obtain ⟨c,hc,hc'⟩ := intermediate_value_Ioo' hx.2 (b.cont.mono (Icc_subset_Icc hx.1 le_rfl)) ⟨hn,hg⟩
    exact (ha.2.trans hc.1).ne (hu ⟨b.rays _ ⟨ha.1.le,ha.2.le.trans hx.2⟩,ha'⟩
      ⟨b.rays _ ⟨hx.1.trans hc.1.le,hc.2.le⟩,hc'⟩)
  have hv := (field_eval _ _).trans h.top
  obtain ⟨G,_,hR⟩ := hr.1.orbit hv (sub_eq_zero.mp hr.2)
  exact nonneutral hf ((Return.neutral_iff_return _).mpr ⟨_,_,_,hR,
    sub_eq_zero.mp ((FourCycles.Confinement.delta_eq hr.1 hv).symm.trans hmax.deriv_eq_zero)⟩)
end Chambers.Fence.Parity
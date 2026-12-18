import AscendLargerSide261

/-! Alternating returns in a saturated upper-side source nest.
An intervening nonattracting orbit needs no simplicity assumption. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Saddle Restoration Confinement One.Stable
variable {p : Params} {m : Plane} {x : ℝ}

namespace Stack
variable (t : Stack p m)
include t

theorem up_cross :
    ∃ G P r, G⊆upperHalfPlane ∧ G∈p.field.nest m ∧ ReturnAt p.field G P r ∧ 1≤deriv P r := by
  have hu := disk_return t.high.periodic t.high.surrounds t.low.zero (horiz p)
    t.high.ray.pos t.high.launch_mem
  have hr (x : ℝ) (hx : x∈Icc t.l t.c) := hu x ⟨t.low.ray.pos.trans_le hx.1,hx.2.trans t.cr.le⟩
  have hf : ∀ x∈Icc t.l t.c, AnalyticAt ℝ (Confinement.delta p.field m) x := fun x hx =>
    ((hr x hx).regular t.low.zero).1.sub analyticAt_id
  have hl : Confinement.delta p.field m t.l=0 := sub_eq_zero.mpr t.low.fix
  have hc : Confinement.delta p.field m t.c=0 := sub_eq_zero.mpr t.mid.fix
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross true t.lc hf ⟨hl.le,hc.ge⟩
  have hs : Cross p m x := by
    rcases t.all ⟨hr x hx,hzx⟩ with he|he|he
    · exact he ▸ t.low
    · exact he ▸ t.mid
    exact he ▸ t.high
  obtain ⟨G,P,r,hG,hv,hP,hd⟩ := middle hs hdx
  exact ⟨G,P,r,hG,strong_orbit hP.periodic t.low.zero (horiz p) t.strong hv,hP,hd⟩

theorem source_slopes (ht : 0<p.field.trace m)
    (he : deriv (Confinement.delta p.field m) t.l≠0 ∧ deriv (Confinement.delta p.field m) t.c≠0 ∧
      deriv (Confinement.delta p.field m) t.r≠0) :
    deriv (Confinement.delta p.field m) t.l<0 ∧ 0<deriv (Confinement.delta p.field m) t.c ∧ deriv (Confinement.delta p.field m) t.r<0 := by
  obtain ⟨L,R,hL,hl,hr,hleft,hright,hret⟩ := window t.high ht t.low.ray.pos (t.lc.trans t.cr).le
  have hu : ∀ x∈Icc L R, HasRay p.field m x := fun x hx => hret x ⟨hL.trans_le hx.1,hx.2⟩
  have a : ZeroAt (Confinement.delta p.field m) L R t.l := ⟨⟨hl,t.lc.trans (t.cr.trans hr)⟩,sub_eq_zero.mpr t.low.fix⟩
  have b : ZeroAt (Confinement.delta p.field m) L R t.c := ⟨⟨hl.trans t.lc,t.cr.trans hr⟩,sub_eq_zero.mpr t.mid.fix⟩
  have c : ZeroAt (Confinement.delta p.field m) L R t.r := ⟨⟨b.1.1.trans t.cr,hr⟩,sub_eq_zero.mpr t.high.fix⟩
  have hf : ∀ x∈Icc L R, AnalyticAt ℝ (Confinement.delta p.field m) x := fun x hx =>
    ((hu x hx).regular t.low.zero).1.sub analyticAt_id
  have hi {x : ℝ} (hx : x∈Icc L R) (hz : Confinement.delta p.field m x=0) := t.all ⟨hu x hx,hz⟩
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross false hl
    (fun _ hx => hf _ ⟨hx.1,hx.2.trans a.1.2.le⟩) ⟨hleft.le,a.2.le⟩
  have hex : x=t.l := by
    rcases hi ⟨hx.1,hx.2.trans a.1.2.le⟩ hzx with hh|hh|hh <;> linarith [hx.2,t.lc,t.cr]
  subst x
  have ha := lt_of_le_of_ne hdx he.1
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross true t.lc
    (fun _ hx => hf _ ⟨hl.le.trans hx.1,hx.2.trans b.1.2.le⟩) ⟨a.2.le,b.2.ge⟩
  have hex : x=t.c := by
    rcases hi ⟨hl.le.trans hx.1,hx.2.trans b.1.2.le⟩ hzx with hh|hh|hh
    · exact (ha.not_ge (hh ▸ hdx)).elim
    · exact hh
    linarith [hx.2,t.cr]
  subst x
  have hb := lt_of_le_of_ne hdx he.2.1.symm
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross false t.cr
    (fun _ hx => hf _ ⟨b.1.1.le.trans hx.1,hx.2.trans hr.le⟩) ⟨b.2.ge,c.2.le⟩
  have hex : x=t.r := by
    rcases hi ⟨b.1.1.le.trans hx.1,hx.2.trans hr.le⟩ hzx with hh|hh|hh
    · linarith [hx.1,t.lc]
    · exact (hb.not_ge (hh ▸ hdx)).elim
    exact hh
  subst x
  exact ⟨ha,hb,lt_of_le_of_ne hdx he.2.2⟩

theorem larger_region (hp : LargerSide p) (hb : 0≤p.β) :
    ∃ b : Positive.Profile, Positive.Represents p b ∧ 0<b.d ∧ b.cutoff^2<b.S ∧
      ¬b.criterion ∧ (One.SourceDomain p b ∨
        (p.q≤1/3 ∧ p.A<p.k/(1+p.q) ∧ b.ρ<One.index p)) := by
  obtain ⟨G,P,r,hG,hm,hP,hd⟩ := t.up_cross
  have hk : 0<p.k := sub_pos.mpr hp.right
  obtain ⟨b,h⟩ := ChamberInputs.larger_represents hp.pos hp.left hk hp.theta hb
    ((regular_nest hp.hp t.low.pos).matched ⟨G,hm⟩)
  have hs := mul_neg_of_pos_of_neg (show 0<1+p.A by linarith [hp.pos]) (t.larger_source hp).2
  rw [h.shift_eq] at hs
  have hu := pos_of_mul_neg_right (neg_of_mul_neg_left hs (add_pos hp.pos b.S_pos).le)
    (neg_nonpos.mpr b.u_pos.le)
  obtain ⟨hS,hc,hv|hv⟩ := ChamberInputs.positive_source_domain hp.hp h hu hG hP hd
  · exact ⟨b,h,hu,hS,hc,.inl hv⟩
  exact ⟨b,h,hu,hS,hc,.inr ⟨hv.1,hv.2.2⟩⟩

end Stack
end Chambers.Ascend

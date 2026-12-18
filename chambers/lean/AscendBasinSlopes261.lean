import AscendBasinStrict261

/-! Alternating slopes of a saturated sink on
the discriminant complement. Conversely each of
the strict tests excludes neutral marked returns. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Saddle Restoration Confinement One.Stable
open Bautin (model)
variable {p : Params} {m : Plane} {x L I J R : ℝ}

theorem simple (h : model p∈U) (t : Cross p m x) : deriv (Confinement.delta p.field m) x≠0 := by
  intro hn
  rw [delta_eq t.ray t.zero,sub_eq_zero] at hn
  obtain ⟨G,_,hr⟩ := t.ray.orbit t.zero t.fix
  apply (regular_iff _).mp h
  right;right;left
  apply (Return.neutral_iff_return _).mpr
  rw [model_field]
  exact ⟨G,_,_,hr,hn⟩

theorem slopes (t : Stack p m) (hu' : model p∈U) (ht : p.field.trace m<0) :
    0<deriv (Confinement.delta p.field m) t.l ∧ deriv (Confinement.delta p.field m) t.c<0 ∧ 0<deriv (Confinement.delta p.field m) t.r := by
  obtain ⟨L,R,hL,hl,hr,hleft,hright,hret⟩ := sink_window t.high ht t.low.ray.pos (t.lc.trans t.cr).le
  have hu : ∀ x∈Icc L R, HasRay p.field m x := fun x hx => hret x ⟨hL.trans_le hx.1,hx.2⟩
  have a : ZeroAt (Confinement.delta p.field m) L R t.l := ⟨⟨hl,t.lc.trans (t.cr.trans hr)⟩,sub_eq_zero.mpr t.low.fix⟩
  have b : ZeroAt (Confinement.delta p.field m) L R t.c := ⟨⟨hl.trans t.lc,t.cr.trans hr⟩,sub_eq_zero.mpr t.mid.fix⟩
  have c : ZeroAt (Confinement.delta p.field m) L R t.r := ⟨⟨b.1.1.trans t.cr,hr⟩,sub_eq_zero.mpr t.high.fix⟩
  have he := And.intro (simple hu' t.low) (And.intro (simple hu' t.mid) (simple hu' t.high))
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


theorem Waves.upper (w : Waves p m L I J R) (hp : SinkMode p) {G : Orbit} (hg : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) : p.field.hyperbolic G := by
  obtain ⟨u,_,hu,he⟩ := launches hg hs
  have hr := disk_return hg hs w.zero (horiz p) hu (he true) _ ⟨hu,le_rfl⟩
  have hv := periodic_fixed hg hs w.zero (horiz p) hu (he true)
  have hne : deriv (Confinement.delta p.field m) (u true)≠0 := w.simple hp ⟨w.zero,w.pos,hr,hv⟩
  rw [delta_eq hr w.zero,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩ := hr.orbit w.zero hv
  have hmem : launch m (u true)∈Γ∩markRay m := hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (he true) hmem.1]
  exact ⟨_,_,hP,hne⟩


end Chambers.Ascend.Basin
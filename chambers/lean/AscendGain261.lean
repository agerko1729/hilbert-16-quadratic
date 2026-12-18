import AscendStack261

/-! Two exterior signs and one outward-moving crossing retain all
three roots. This works uniformly up to coalescence. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement One.Stable
variable {p : Params} {m : Plane} {L R x : ℝ}

theorem Stack.outside (s : Stack p m) (w : OneSide p) (hr : s.r<R)
    (hh : ∀ r∈Icc s.r R, HasRay p.field m r) : delta p.field m R<0 := by
  by_contra! hn
  have h₀ : delta p.field m s.r=0 := sub_eq_zero.mpr s.high.fix
  have ha : ∀ r∈Icc s.r R, AnalyticAt ℝ (delta p.field m) r := fun r hz =>
    ((hh r hz).regular s.low.zero).1.sub analyticAt_id
  obtain ⟨y,hy,hz,hd⟩ := find_cross true hr ha ⟨h₀.le,hn⟩
  rcases s.all ⟨hh y hy,hz⟩ with hv|hv|rfl
  · linarith [hy.1,s.lc,s.cr]
  · linarith [hy.1,s.cr]
  exact (s.slopes w).2.2.not_ge hd

theorem growth (ht : p.field.trace m≠0) (hm : p.field.eval m=0) (hy : 0<m.2)
    (hx : x∈Ioo L R) (hh : ∀ r∈Icc L R, HasRay p.field m r)
    (hl : 0<delta p.field m L) (hr : delta p.field m R<0)
    (hz : delta p.field m x=0) (hd : 0<deriv (delta p.field m) x) :
    Nonempty (Stack p m) := by
  have ha : ∀ r∈Icc L R, AnalyticAt ℝ (delta p.field m) r := fun r h =>
    ((hh r h).regular hm).1.sub analyticAt_id
  have low : Icc L x⊆Icc L R := Icc_subset_Icc_right hx.2.le
  have high : Icc x R⊆Icc L R := Icc_subset_Icc_left hx.1.le
  obtain ⟨a,ha',h₀,hd₀⟩ := find_cross false hx.1 (fun r h => ha r (low h)) ⟨hl.le,hz.le⟩
  obtain ⟨b,hb,h₁,hd₁⟩ := find_cross false hx.2 (fun r h => ha r (high h)) ⟨hz.ge,hr.le⟩
  have h₀' : a<x := lt_of_le_of_ne ha'.2 (fun he => hd.not_ge (he ▸ hd₀))
  have h₁' : x<b := lt_of_le_of_ne hb.1 (fun he => hd.not_ge (he.symm ▸ hd₁))
  exact ⟨⟨a,x,b,h₀',h₁',⟨hm,hy,hh _ (low ha'),sub_eq_zero.mp h₀⟩,
    ⟨hm,hy,hh _ (Ioo_subset_Icc_self hx),sub_eq_zero.mp hz⟩,
    ⟨hm,hy,hh _ (high hb),sub_eq_zero.mp h₁⟩,ht⟩⟩

theorem gain (ht : 0<p.field.trace m) (hm : p.field.eval m=0) (hy : 0<m.2)
    (hx : x<R) (hh : ∀ r∈Icc x R, HasRay p.field m r) (hr : delta p.field m R<0)
    (hz : delta p.field m x=0) (hd : 0<deriv (delta p.field m) x) :
    Nonempty (Stack p m) := by
  let s : Cross p m x := ⟨hm,hy,hh _ ⟨le_rfl,hx.le⟩,sub_eq_zero.mp hz⟩
  obtain ⟨L,_,hL,hl,hu,he,_,hf⟩ := window s ht s.ray.pos le_rfl
  apply growth ht.ne' hm hy ⟨hl,hx⟩ _ he hr hz hd
  intro r hg
  rcases le_total x r with h|h
  · exact hh r ⟨h,hg.2⟩
  exact hf r ⟨hL.trans_le hg.1,h.trans hu.le⟩

end Chambers.Ascend

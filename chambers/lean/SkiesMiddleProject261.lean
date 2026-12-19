import SkiesMiddleEndpoint261

/-! Whenever a source return survives to a strictly positive
saddle trace, the same four-mark pencil admits a double nest. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {w : Data} {s t : ℝ}
theorem at_seen (w : Data) (t : ℝ) : seen (atRate w t)=seen w := by simp only [seen,reset]
variable (h : w.Roots)
include h
theorem rate_saddle (t : ℝ) : w.B*tr (atRate w t).f w.s=t+rise w*b w*(H w-b w) := by
  have he := chase (at_roots h t)
  rw [(at_roots h t).tq,show (atRate w t).U₁ (atRate w t).C=t from rt _ _] at he
  exact he
theorem seen_open_ball (ht : t∈seen w) : t^2<4*(w.C^2*det w.f w.q) := by
  have hu := Lit.turns (at_roots h t) (s:=1) (.inr ⟨by rw [one_mul];exact at_pos h ht.1,ht.2⟩)
  unfold Turns at hu
  rw [at_det h] at hu
  calc
    _ = w.C^2*tr (atRate w t).f w.q^2 := by rw [←mul_pow,at_rate h]
    _ < w.C^2*(4*det w.f w.q) := mul_lt_mul_of_pos_left hu (sq_pos_of_pos h.hC)
    _ = _ := by ring
theorem closed_seen (ht : t∈closure (seen w)) : tr (atRate w t).f w.q^2≤4*det (atRate w t).f w.q := by
  have he : t^2≤4*(w.C^2*det w.f w.q) :=
    closure_minimal (show seen w⊆{t|t^2≤4*(w.C^2*det w.f w.q)} from fun _ hv=>(seen_open_ball h hv).le)
      (isClosed_le (continuous_id.pow 2) continuous_const) ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.hC)
  rw [←mul_pow,at_rate h,show det (atRate w t).f w.q=det w.f w.q from at_det h t,
    mul_left_comm]
  exact he
theorem seen_max (hs : s∈seen w) : ∃t∈closure (seen w),∀ u∈seen w,u≤t := by
  have hn : seen w⊆Icc 0 (4*(w.C^2*det w.f w.q)+1) := by
    intro u hu
    exact ⟨hu.1.le,by nlinarith only [seen_open_ball h hu,sq_nonneg (u-1)]⟩
  obtain ⟨t,ht,hg⟩ := (isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal hn isClosed_Icc)).exists_isGreatest ⟨s,subset_closure hs⟩
  exact ⟨t,ht,fun _ hh=>hg (subset_closure hh)⟩

theorem Wake.resolve (hu : 0<test w) (ht : t∈closure (seen w)) (hp : 0<t)
    (hs : 0<tr (atRate w t).f w.s) (hn : ¬Works w) : Wake (atRate w t) := by
  by_contra he
  have hr := at_roots h t
  have hv := closed_seen h ht
  have hb := (single hr hu hv).expands hs
  have hc : Continuous (fun q : ℝ × Space=>((atRate w q.1).f,q.2)) :=
    ((continuous_rate h).comp continuous_fst).prodMk continuous_snd
  have hk : ∀ᶠ u in 𝓝 t,∀p∈disk,¬Limit.pointed (atRate w u).f p := by
    apply Chambers.disk_compact.eventually_forall_of_forall_eventually
    intro p _
    by_contra! hz
    obtain ⟨z,T,hz,_⟩ := Limit.SoleKnot.pointed_limit hr.regular_roots hr.chart.infty.1 hb
      (not_weak hr hv (at_pos h hp) p) ((hc.tendsto (t,p)).frequently hz)
    exact he ⟨_,hz.projects,wraps_closed hr hv _ hz.projects,hr.zn.2.1⟩
  apply mem_closure_iff_frequently.mp ht
  filter_upwards [hk] with u hh hw
  obtain ⟨p,hp,hz⟩ := hw.2.marked (at_roots h u) (mt (reuse _ _).mp hn) hu (at_pos h hw.1)
  exact hh _ hp hz

theorem works_of_seen (hu : 0<test w) (ht : t∈seen w) (hp : 0<tr (atRate w t).f w.s) : Works w := by
  by_contra hn
  obtain ⟨E,hE,hh⟩ := seen_max h ht
  have hpos := h.hC.trans h.hB
  have hs : 0<tr (atRate w E).f w.s := by
    apply pos_of_mul_pos_right _ hpos.le
    rw [rate_saddle h]
    exact ((mul_pos hpos hp).trans_eq (rate_saddle h t)).trans_le (add_le_add_left (hh t ht) _)
  have he := ht.1.trans_le (hh t ht)
  obtain ⟨v,hv,hv'⟩ := (Wake.resolve h hu hE he hs hn).rises (at_roots h E) (mt (reuse _ _).mp hn) hu (at_pos h he)
  rw [rt] at hv'
  rw [at_seen] at hv
  exact hv'.not_ge (hh _ hv)

end Chambers.Skies.Median
import SkiesMiddleEqual261

/-! Classification of circuit locations at a central focus. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (h : w.Roots) {N : Network w.f}
include h
theorem exclusive (ht : tr w.f w.q^2<4*det w.f w.q) : w.phase<0 ∧ tr w.f w.p<0 ∧ 0<tr w.f w.r := by
  have he : w.phase<0 := lt_of_not_ge (fun hv=>ht.not_gt (h.inner (h.after_gate hv)).2)
  have hl := h.turn (-w.d)
  have hp := (hl.left_needs (hl.weak_west (add_neg_cancel _))).1
  rw [Data.skew_phase] at hp
  have hr := h.turn (w.U₂ w.v)
  have ht : (w.skew (w.U₂ w.v)).U₂ (w.skew (w.U₂ w.v)).v=0 := by
    change (w.skew (w.U₂ w.v)).U₂ w.v=0
    rw [Data.skew_rate,sub_self]
  have hq := (hr.right_needs (hr.weak_east ht)).1
  rw [Data.skew_phase] at hq
  rw [h.west_sign,h.east_sign]
  exact ⟨he,div_neg_of_neg_of_pos (by linarith only [he,hp]) h.posA,div_pos (by linarith only [he,hq]) h.v⟩

theorem pivot (ht : tr w.f w.q^2<4*det w.f w.q) (N : Network w.f) : N.Pivot w.q := by
  obtain ⟨u,hu⟩ := N.pivot_of_three h.chart.infty.1 h.regular_roots h.chart.infty.2
  have hp := (exclusive h ht).1
  have hs : Ribbon w.f u N.support := .inr ⟨_,hu,rfl⟩
  rcases h.marks hu.zero hu.pos.le with rfl|rfl|rfl
  · exact (hp.not_gt (h.upper_phase hs)).elim
  · exact hu
  · exact (hp.not_gt (h.lower_phase hs)).elim

theorem circuit_type (hn : N.Pivot w.q) :
    (N.Interior ∧ 0<(lo w).δ ∧ (hi w).δ<0) ∨
    ((∀q∈N.knots,q.2=0) ∧ (lo w).δ<0 ∧ 0<(hi w).δ) ∨
    ((lo w).δ=0 ∧ (hi w).δ=0) := by
  by_cases he : N.Interior
  · obtain ⟨q,hq⟩ := N.inhabit
    have hh (r : Mast w) := r.reaches h hn (fun hd=>r.not_interior h hn hd he) hq (he _ (N.knot_mem hq))
    exact .inl ⟨he,by simpa [lo] using hh (lo w),by simpa [hi] using hh (hi w)⟩
  right
  by_cases hp : ∀q∈N.knots,q.2=0
  · have hh (r : Mast w) : r.σ*r.δ<0 :=
      (r.coast h hn he).lt_of_ne (mul_ne_zero r.ne (fun hd=>r.not_sea h hn hd hp))
    exact .inl ⟨hp,by simpa [lo] using hh (lo w),by simpa [hi] using hh (hi w)⟩
  push_neg at hp
  obtain ⟨q,hq,hq'⟩ := hp
  have hh (r : Mast w) : r.δ=0 := (mul_eq_zero.mp (le_antisymm (r.coast h hn he)
    (r.inland h hn hq ((N.isSaddle hq).1.2.lt_of_ne' hq')))).resolve_left r.ne
  exact .inr ⟨hh _,hh _⟩

theorem is_finite (hn : N.Pivot w.q) (ht : 0<test w) : N.Interior ∧ 0<(lo w).δ ∧ (hi w).δ<0 := by
  have hh := (Mast.delta_diff w).symm ▸ (mul_pos (add_pos h.posA h.v) ht)
  rcases circuit_type h hn with he|he|he
  · exact he
  · linarith only [hh,he.2.1,he.2.2]
  linarith only [hh,he.1,he.2]
theorem is_coastal (hn : N.Pivot w.q) (ht : test w<0) :
    (∀q∈N.knots,q.2=0) ∧ (lo w).δ<0 ∧ 0<(hi w).δ := by
  have hh := (Mast.delta_diff w).symm ▸ (mul_neg_of_pos_of_neg (add_pos h.posA h.v) ht)
  rcases circuit_type h hn with he|he|he
  · linarith only [hh,he.2.1,he.2.2]
  · exact he
  linarith only [hh,he.1,he.2]
end Chambers.Skies.Median
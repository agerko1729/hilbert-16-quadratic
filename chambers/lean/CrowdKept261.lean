import CrowdDrops261

/-! The eligible occupied mark either faces a positive-trace
station across the axis or is the only lower-half-plane station. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {w : Binest.Data} {t : ℝ} {m : Plane}

theorem Roots.lone (h : Roots w) (ho : Oval (w.chart t)) (ht : tr (w.F t) w.b<0) :
    occupied (w.F t) w.b := by
  have he := ht
  rw [w.rateR h.B.ne'] at he
  have hx : w.right<t := by linarith only [(div_lt_iff₀ h.B).mp he]
  have hs := h.other ho hx.le
  obtain ⟨G,hG,hb⟩ := hs.showUp.resolve_left (fun e=>ht.ne ((field_trace _ _).symm.trans e))
  exact ⟨G,((signed_low ⟨ho,h.right.trans hx,h.full t⟩ hs.zero h.sides.2.1 ht.ne).member
    ((field_eval _ _).trans hs.zero) hG hb).1⟩

structure Kept (w : Binest.Data) (t : ℝ) (m : Plane) : Prop extends Roots w where
  regular : w.F t∈U
  oval : Oval (w.chart t)
  tilt : t≠0
  has : occupied (w.F t) m
  alone : equalCounts (sizes (w.F t) m)

theorem kept {x : SecWeak.Row} (h : row x) :
    ∃w t m i,Kept w t m ∧ JoinedIn U (orient i x.val) (w.F t) ∧ Suitable i (w.F t) m := by
  obtain ⟨w,t,⟨i,k⟩,h,ho,ht⟩ := packed h x.2.1
  obtain ⟨m,ha,hb⟩ := marked k
  exact ⟨w,t,m,i,⟨h,k.target_mem,ho,ht,ha.occ,hb⟩,k,ha⟩

namespace Kept
variable (h : Kept w t m)
include h
theorem bot : tr (w.F t) w.b≠0 := trace_ne_zero h.regular _ (h.toRoots.poles t).2.1 (h.toRoots.signs t).2.1
theorem upper : tr (w.F t) w.a≠0 := trace_ne_zero h.regular _ (h.toRoots.poles t).1 (h.toRoots.signs t).1
theorem splits : (m=w.a ∧ 0<tr (w.F t) w.b) ∨ (m=w.b ∧ tr (w.F t) w.b<0) := by
  rcases lt_or_gt_of_ne h.bot with ht|ht
  · exact .inr ⟨(unique_of_equal h.alone (h.toRoots.lone h.oval ht)).symm,ht⟩
  obtain ⟨hz,hf⟩ := occupied_focus h.has
  rcases h.toRoots.focus_eq h.oval hz hf with he|he
  · exact .inl ⟨he,ht⟩
  subst m
  obtain ⟨G,hG,_,hm⟩ := h.has
  exact (h.toRoots.unmarked h.oval h.tilt ht (carries_iff.mpr ⟨G,hG.1,hm⟩)).elim

theorem signs : 0<tr (w.F t) m ∧ 2≤(Zeros.sources (w.F t)).ncard ∨
    tr (w.F t) m<0 ∧ 2≤(Zeros.sinks (w.F t)).ncard := by
  have hf := Zeros.finite (regular_of_mem h.regular) (simple_of_mem h.regular)
  obtain ⟨hz,hd⟩ := occupied_focus h.has
  have hd' : 0<det (w.F t) m := by linarith only [hd,sq_nonneg (tr (w.F t) m)]
  rcases lt_or_gt_of_ne (occupied_trace h.regular h.has) with ht|ht
  · have hm : m≠w.y := by rintro rfl;exact (h.toRoots.node h.oval).2.not_ge hd.le
    refine .inr ⟨ht,?_⟩
    rw [←ncard_pair hm]
    exact ncard_le_ncard (pair_subset ⟨hz,hd',ht⟩
      ⟨(h.toRoots.poles t).2.2.2,(h.toRoots.signs t).2.2.2,(h.toRoots.node h.oval).1⟩) (hf.subset fun _ h=>h.1)
  obtain ⟨he,hu⟩ := h.splits.resolve_right (fun ⟨he,hu⟩=>hu.not_gt (he ▸ ht))
  have hm : m≠w.b := by
    intro hv
    have hh := h.toRoots.sides.1
    rw [←he,hv] at hh
    exact h.toRoots.sides.2.1.not_gt hh
  refine .inl ⟨ht,?_⟩
  rw [←ncard_pair hm]
  exact ncard_le_ncard (pair_subset ⟨hz,hd',ht⟩ ⟨(h.toRoots.poles t).2.1,(h.toRoots.signs t).2.1,hu⟩)
    (hf.subset fun _ h=>h.1)
end Kept
end Chambers.Fence.Crowd

import SingleHeight261
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Twin.Pair
variable {v : Well}
structure Inlet (v : Well) : Prop extends v.Wide where
  gap : v.seed^2<v.width
  other : 0<v.barrier
  merit : 0<v.score
structure Stream (v : Well) : Prop extends v.Inlet where
  top : 0<v.traceSeed v.a
  below : 0<v.traceSeed (-v.c) ∨ 4*v.indexN≤v.traceSeed (-v.b)^2
theorem Inlet.opp (w : v.Inlet) : 0<v.link.β := mul_pos w.toWide.step w.other
theorem Inlet.traceN (w : v.Inlet) : 0<v.traceSeed (-v.b) := by
  rw [w.toWide.barrier]
  exact mul_pos (mul_pos (by norm_num) w.toWide.step) w.other

theorem Stream.rim (h : v.Stream) {p : Plane} (hz : vel (v.ear v.seed) p=0)
    (hn : p≠(1,0)) : tr (v.ear v.seed) p<0 ∨ act (v.axes v.seed) p+v.middle=v.pole (-v.c) := by
  have hw := h.toWide
  have hc := hw.sec_pair h.gap
  let q := act (v.axes v.seed) p+v.middle
  have hu : vel (-v.F v.seed) q=0 := (Wheel.frame_zeros hc _).mpr hz
  rw [Node.neg_vel,neg_eq_zero] at hu
  have he : q≠v.M := by rw [←hw.ear_base (t:=v.seed)];exact hc.conjugacy.map.injective.ne hn
  have hm : tr (v.ear v.seed) p= -tr (v.F v.seed) q := by rw [←(hc.eigenvalues p).1,Node.neg_tr]
  rw [hm]
  rcases hw.list hu with e|e|e|e
  · exact (he e).elim
  · left;rw [e];exact neg_neg_of_pos h.top
  · left;rw [e];exact neg_neg_of_pos h.toInlet.traceN
  exact .inr e

theorem Stream.pure (h : v.Stream) : v.link.Pure := by
  have hw := h.toWide
  have hc := hw.sec_pair h.gap
  have hh : v.link.RailData := hw.twin_rail h.gap
  have ha : angularTag (v.link.form 0)=1 := hw.twin_one h.gap
  have hb := h.toInlet.opp
  have hf : v.link.quantity<0 := hw.focal.mpr h.merit
  rcases h.below with hu|hu
  · apply hh.strict ha hb hf
    rw [pin_link]
    intro p hp hn
    rcases h.rim hp hn with he|he
    · exact he
    rw [←(hc.eigenvalues p).1,he,Node.neg_tr]
    exact neg_neg_of_pos hu
  apply hh.confined ha hb hf
  · rw [pin_link]
    apply no_focus
    rw [←(hc.eigenvalues (-1,0)).2,←(hc.eigenvalues (-1,0)).1,hw.ear_other,Node.neg_tr,neg_sq,Node.neg_det,
      hw.indexN]
    exact hu
  rw [pin_link]
  intro p hp hn
  rcases h.rim hp hn with he|he
  · exact .inl he
  exact .inr (hw.backwards h.gap (by rw [he];exact inv_lt_zero.mpr (neg_neg_of_pos (hw.left.trans hw.lower))))
def boat (v : Well) := v.link.ride 1 (-v.link.β)
theorem Stream.inside (h : v.Stream) : v.boat∈mixed := h.pure.inside
end Chambers.Flank.Well
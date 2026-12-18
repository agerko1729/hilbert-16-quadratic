import TestSafe261
import TestSides261
import Interior261
open Set
noncomputable section
namespace Chambers.Tests.Dual
open Chambers.Affine
open Chambers.Wheel (Safe)
open Chambers.Offset (Raw)
variable {p : Raw} {m n : Plane} (h : Dual p m n)
include h

theorem top_safe (hs : SimpleZeros p.make) (hi : ¬badInfinity p.make) : Safe p.make m := by
  rcases h.cones with ht|ht
  · exact raw_safe ht h.top.zero h.hi hs hi h.top.det h.top.showUp
  have a := map_right p
  have b := h.mirror
  apply Safe.rev
  apply Safe.pull a
  rw [mx_formula]
  exact raw_safe ht b.top.zero b.hi (Wheel.simple_push a (Wheel.simple_rev hs))
    (mt a.inverse.infinity (Node.neg_infinity hi)) b.top.det b.top.showUp

theorem bottom_safe (hs : SimpleZeros p.make) (hi : ¬badInfinity p.make) : Safe p.make n := by
  have a := map_down p
  apply Safe.pull a
  rw [my_formula]
  exact h.lower.top_safe (Wheel.simple_push a hs) (mt a.inverse.infinity hi)

theorem no_circuit (hs : SimpleZeros p.make) (hi : ¬badInfinity p.make) (hl : leadingTag p.make ≠ 2)
    (ha : ∀ z, vel p.make z=0 → 0<det p.make z → z=m ∨ z=n) : ¬circuit p.make := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨u,K,hu,hm,hk,hj⟩ := Wheel.anchored_network (N.interior hi hl) hs hi h.top.zero h.top.det
  rw [Node.Focus,trace_jac,determinant_jac] at hm
  rcases ha u hu (by linarith [sq_nonneg (tr p.make u)]) with rfl|rfl
  · exact h.top_safe hs hi _ hk hj
  exact h.bottom_safe hs hi _ hk hj

def direction (p : Raw) : ℝ := if p.q<0 then p.B else -p.B
theorem signed : Signed (field p.make) m (direction p) ∧ Signed (field p.make) n (-direction p) := by
  rcases h.range with ⟨hq,ha⟩|⟨hq,hq',ha⟩
  · rw [direction,ite_eq_left hq]
    exact one_raw h.offset hq ha h.top.zero h.hi h.bottom.zero h.lo
  rw [direction,ite_eq_right hq.not_gt,neg_neg]
  exact three_raw h.offset hq hq' ha h.top.zero h.hi h.bottom.zero h.lo h.top.showUp h.bottom.showUp

theorem no_neutral (ha : ∀ z, vel p.make z=0 → 0<det p.make z → z=m ∨ z=n) : ¬neutral p.make := by
  apply Capture.nonneutral_of_hyperbolic
  intro G hG
  obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_trace,field_det] at hd
  rcases ha q ((field_eval _ _).symm.trans hz) (by linarith [sq_nonneg (tr p.make q)]) with rfl|rfl
  · exact (h.signed.1.member hz hG hh).2
  exact (h.signed.2.member hz hG hh).2

end Chambers.Tests.Dual

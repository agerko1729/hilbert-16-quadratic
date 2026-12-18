import ShiftMarks261
import ForceMove261

/-! The original rim prevents a new saddle circuit around the
occupied mark as the source trace decreases to zero. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open FourCycles (Conjugacy)
variable {f g : Coeff} {m : Plane} {M : Matrix2} {u : Plane}

theorem Forced.push (h : Forced f m) (b : Pushes M u f g) : Forced g (act M m+u) := by
  let Q := change (inv M) (-act (inv M) u)
  have hm := b.inverse.nonsingular
  have he : Q g=f := (change_spec _ _ g hm).unique b.inverse
  have c : Continuous Q := change_cont continuous_const continuous_const continuous_id (fun _ => hm)
  have hq : Tendsto Q (𝓝 g) (𝓝 f) := he ▸ c.tendsto g
  filter_upwards [hq.eventually h] with k hk h₀
  have hu := (change_spec (inv M) (-act (inv M) u) k hm)
  let v := hu.conjugacy
  have ht : v.map (act M m+u) = m := by
    change act (inv M) (act M m+u)+ -act (inv M) u=m
    rw [act_add,inv_act _ _ b.nonsingular];simp
  have hx := v.equilibrium ((field_eval _ _).trans h₀)
  rw [field_eval,ht] at hx
  obtain ⟨G,hG,hs⟩ := hk hx
  have hy := Conjugacy.surrounds_map v.map.symm hs
  rw [←ht,Homeomorph.symm_apply_apply] at hy
  exact ⟨_,v.symm.periodic hG,hy⟩
end Chambers.Tests

namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {i e t : ℝ}

structure Rider (a : Pair) (e i : ℝ) : Prop extends a.RailData where
  sign : i^2=1
  regular : a.form e∈U
  source : 0<tr (a.form e) (i,0)
  cycle : occupied (a.form e) (i,0)
  alone : (sizes (a.form e) (i,0)).2 ≤ 1
  vacant : ¬occupied (a.form e) (-i,0)

theorem Rider.rotor (h : a.Rider e i) (ht : t≤e) (hs : 0≤tr (a.form t) (i,0)) :
    Rotor (a.atMark i t) :=
  rotates h.good h.sign ht hs (occupied_focus h.cycle).2

theorem Rider.moved (h : a.Rider e i) :
    occupied (a.atMark i e) 0 ∧ (sizes (a.atMark i e) 0).2 ≤ 1 := by
  have ht := (a.frame h.sign e).sizes_eq (i,0)
  rw [base h.sign] at ht
  rw [occupied_iff,←ht,←occupied_iff]
  exact ⟨h.cycle,h.alone⟩

theorem Rider.showUp (h : a.Rider e i) (ht : t<e) (hs : 0≤tr (a.form t) (i,0)) :
    Tests.At (a.form t) (i,0) := by
  rcases hs.eq_or_lt with hz|hs
  · exact ⟨a.root h.sign,a.regular_axis h.good h.sign,.inl ((field_trace _ _).trans hz.symm)⟩
  obtain ⟨G,hG,_,hS⟩ := h.cycle
  exact h.toRailData.lift h.sign ht hs ⟨a.root h.sign,a.regular_axis h.good h.sign,.inr ⟨G,hG.1,hS⟩⟩

theorem Rider.safe (h : a.Rider e i) (ht : t<e) (hs : 0≤tr (a.form t) (i,0)) :
    Safe (a.form t) (i,0) := by
  have hi := h.sign
  have h₁ := h.rotor le_rfl h.source.le
  have h₂ := h.rotor ht.le hs
  have hd := mark_index h.good hi e
  obtain ⟨G,hG,_,hS⟩ := h.moved.1
  have hg := periodic_guard h₁ hd hG.1 hS
  have hu := (a.frame hi e).regular.mpr h.regular
  apply Safe.pull (a.frame hi t)
  rw [base hi]
  intro K hK hk
  have hh := hK.guard h₂ (mark_index h.good hi t)
  exact (a.rail h.good h.skew hi e).separate (a.rail h.good h.skew hi t) hg (RegularRim.of_orbit hG.1)
    hh (fun _ hp => hK.knots _ hp.1) hu hd ((mark_trace hi e).symm ▸ h.source) h.moved.2 (h.toRailData.mark_finite hi t)
    (a.good_axis h.good hi t) (a.good_axis h.good hi e) (a.mark_shift hi e t) (sub_pos.mpr ht) hk

theorem Rider.forced (h : a.Rider e i) (ht : t≤e) (hs : 0<tr (a.form t) (i,0)) :
    Tests.Forced (a.form t) (i,0) := by
  have hi := h.sign
  have h₁ := h.rotor le_rfl h.source.le
  have h₂ := h.rotor ht hs.le
  have hd := mark_index h.good hi e
  have hu := (a.frame hi e).regular.mpr h.regular
  have hy := (a.rail h.good h.skew hi e).forced h₁ hu h.moved.1 hd h₂ ((mark_trace hi t).symm ▸ hs)
    (mark_index h.good hi t) (simple_push (a.frame hi t) (h.toRailData.simple t))
    (leading_of_good_infinity (Frames.transport (a.frame hi t) (h.toRailData.inf t).1))
    (sub_nonneg.mpr ht) (a.mark_shift hi e t)
  have hm := hy.push (a.frame hi t).inverse
  rw [←base hi,act_add,inv_act _ _ (a.frame hi t).nonsingular] at hm
  simpa using hm
end Chambers.Twin.Pair
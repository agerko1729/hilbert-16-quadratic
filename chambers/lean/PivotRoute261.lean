import PivotCases261
import WheelLink261

/-! Finitely many tracks suffice to construct the compact affine
support of a closed chain. A scalar which strictly increases along
all of these tracks cannot exist. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel

variable {f : Coeff} {a b c : Space} {z : ℝ → Space} {S K : Set Plane}

def Climbs (f : Coeff) (K : Set Plane) (F : Plane → ℝ) : Prop :=
  (∀ q ∈ K, ContinuousAt F q) ∧ ∀ z, Trajectory f z → (∀ t, 0 < (z t).2) →
    (∀ t, affine (z t) ∈ K) → StrictMono (F ∘ (affine ∘ z))

theorem Climbs.sub {F : Plane → ℝ} (h : Climbs f K F) (hS : S ⊆ K) : Climbs f S F :=
  ⟨fun q hq => h.1 q (hS hq),fun z e hw hq => h.2 z e hw (fun t => hS (hq t))⟩

structure Route (N : Network f) (a b : Space) (K : Set Plane) : Prop where
  size : IsCompact K
  sub : K ⊆ affine '' N.support
  through : ∀ q ∈ K, vel f q ≠ 0 → localArc f K q
  climb : ∀ F, Climbs f K F → F (affine a) < F (affine b)

variable {N : Network f}

theorem route_arc (H : N.Interior) (e : N.Track a b z) :
    Route N a b (insert (affine a) (insert (affine b) (range (affine ∘ z)))) := by
  have C := N.chart H
  have ha := N.knot_mem e.left
  have hb := N.knot_mem e.right
  have hl := (C.cont _ ha).tendsto.comp e.start
  have hr := (C.cont _ hb).tendsto.comp e.stop
  have hc : Continuous (affine ∘ z) :=
    continuous_iff_continuousAt.mpr fun t => (C.ode _ _ _ e t).continuousAt
  have hw (t : ℝ) := H _ (N.track_mem e t)
  refine ⟨arc_compact hc hl hr,?_,?_,?_⟩
  · rintro _ (rfl|rfl|⟨t,rfl⟩)
    · exact ⟨_,ha,rfl⟩
    · exact ⟨_,hb,rfl⟩
    exact ⟨_,N.track_mem e t,rfl⟩
  · rintro _ (rfl|rfl|⟨t,rfl⟩) hp
    · exact (hp (C.knot _ e.left).1).elim
    · exact (hp (C.knot _ e.right).1).elim
    exact (at_range e.orbit hw t).mono (fun _ h => .inr (.inr h))
  intro F h
  have hm := h.2 z e.orbit hw (fun t => .inr (.inr ⟨t,rfl⟩))
  exact ends_lt hm ((h.1 _ (.inl rfl)).tendsto.comp hl)
    ((h.1 _ (.inr (.inl rfl))).tendsto.comp hr)

theorem Route.next (ha : Route N a b S) (hb : Route N b c K) : Route N a c (S ∪ K) :=
  ⟨ha.size.union hb.size,union_subset ha.sub hb.sub,
    fun q hq hv => hq.elim (fun hq => (ha.through q hq hv).mono subset_union_left)
      (fun hq => (hb.through q hq hv).mono subset_union_right),
    fun F h => (ha.climb F (h.sub subset_union_left)).trans (hb.climb F (h.sub subset_union_right))⟩

theorem route (H : N.Interior) (h : Relation.TransGen (graphOn f N.knots) a b) :
    ∃ K, Route N a b K := by
  induction h with
  | single e =>
    obtain ⟨z,hz⟩ := N.witness e
    exact ⟨_,route_arc H hz⟩
  | tail _ e ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨z,hz⟩ := N.witness e
    exact ⟨_,hK.next (route_arc H hz)⟩

structure Round (f : Coeff) (p : Plane) (K : Set Plane) : Prop where
  zero : vel f p = 0
  focus : tr f p^2 < 4*det f p
  size : IsCompact K
  outside : p ∉ K
  through : ∀ q ∈ K, vel f q ≠ 0 → localArc f K q
  saddle : ∀ q ∈ K, vel f q = 0 → det f q < 0
  turns : ∀ q ∈ K, vel f q ≠ 0 → 0 < Network.sense f p * Affine.wedge (q-p) (vel f q)
  closed : ∀ F, ¬Climbs f K F

theorem round_network (H : N.Interior) {p : Plane} (hp : N.Pivot p) :
    ∃ K, Round f p K := by
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨K,hK⟩ := route H (N.go _ ha _ ha)
  have C := N.chart H
  refine ⟨K,hp.zero,hp.focus,hK.size,?_,hK.through,?_,?_,fun _ h => lt_irrefl _ (hK.climb _ h)⟩
  · intro he
    obtain ⟨q,hq,hh⟩ := hK.sub he
    exact C.avoids hp.zero hp.pos.le hq hh
  · intro q hq he
    obtain ⟨_,hv|⟨i,j,z,e,t,rfl⟩,rfl⟩ := hK.sub hq
    · exact (C.knot _ hv).2
    exact (C.move _ _ _ e t he).elim
  intro q hq he
  obtain ⟨_,hv|⟨i,j,z,e,t,rfl⟩,rfl⟩ := hK.sub hq
  · exact (he (C.knot _ hv).1).elim
  exact hp.affine_angular e t (H _ (N.track_mem e t))

end Chambers.Wheel
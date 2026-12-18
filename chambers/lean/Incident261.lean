import Network261
import Barriers261

/-! A recurrent vertex on an invariant hypersurface has at least one
incident track entirely contained in it when the normal rate is nonzero. -/
open Set Filter
open scoped Topology
namespace Chambers.Barrier

variable {u a : ℝ → ℝ}

theorem goes_left (hd : ∀ t, HasDerivAt u (a t * u t) t)
    (ht : Tendsto u atBot (𝓝 0)) {r : ℝ}
    (ha : Tendsto a atBot (𝓝 r)) (hn : ∀ t, u t ≠ 0) : 0 ≤ r := by
  by_contra! he
  obtain ⟨s,hs⟩ := eventually_atBot.1 (ha.eventually (eventually_lt_nhds he))
  have hcont : Continuous (fun t => (u t)^2) :=
    continuous_iff_continuousAt.mpr fun t => ((hd t).pow 2).continuousAt
  have hanti : StrictAntiOn (fun t => (u t)^2) (Iic s) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _) hcont.continuousOn
    intro t ht
    have hs' := hs t (show t ∈ Iic s from interior_subset ht)
    change deriv (u ^ 2) t < 0
    rw [((hd t).pow 2).deriv]
    have he' := mul_neg_of_neg_of_pos hs' (sq_pos_of_ne_zero (hn t))
    norm_num
    nlinarith only [he']
  have ht' : Tendsto (fun t => (u t)^2) atBot (𝓝 0) := by simpa using ht.pow 2
  obtain ⟨t,hst,hv⟩ := ((eventually_lt_atBot s).and
    (ht'.eventually (eventually_lt_nhds (sq_pos_of_ne_zero (hn s))))).exists
  exact (hanti hst.le (show s ≤ s from le_refl s) hst).not_gt hv

theorem goes_right (hd : ∀ t, HasDerivAt u (a t * u t) t)
    (ht : Tendsto u atTop (𝓝 0)) {r : ℝ}
    (ha : Tendsto a atTop (𝓝 r)) (hn : ∀ t, u t ≠ 0) : r ≤ 0 := by
  have hh (t : ℝ) : HasDerivAt (fun v => u (-v)) ((-a (-t)) * u (-t)) t :=
    ((hd (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  exact neg_nonneg.mp (goes_left hh (ht.comp tendsto_neg_atBot_atTop)
    ((ha.comp tendsto_neg_atBot_atTop).neg) (fun t => hn (-t)))

end Chambers.Barrier

namespace Chambers.Network

variable {f : Coeff} (N : Network f) {L A : Space → ℝ}

structure Invariant (L A : Space → ℝ) : Prop where
  value : ∀ p ∈ N.knots, ContinuousAt L p
  rate : ∀ p ∈ N.knots, ContinuousAt A p
  time : ∀ a b z, N.Track a b z → Continuous (A ∘ z)
  ode : ∀ a b z, N.Track a b z → ∀ t, HasDerivAt (L ∘ z) (A (z t) * L (z t)) t
  normal : ∀ a ∈ N.knots, L a = 0 → A a ≠ 0

variable {N}
theorem Invariant.constant (h : N.Invariant L A) {a b : Space} {z : ℝ → Space}
    (e : N.Track a b z) (s t : ℝ) :
    Barrier.scale (A ∘ z) s * L (z s) = Barrier.scale (A ∘ z) t * L (z t) :=
  Barrier.linear_constant (h.time _ _ _ e) (h.ode _ _ _ e) s t

theorem Invariant.dichotomy (h : N.Invariant L A) {a b : Space} {z : ℝ → Space}
    (e : N.Track a b z) : (∀ t, L (z t) = 0) ∨ (∀ t, L (z t) ≠ 0) := by
  by_cases he : ∃ t, L (z t) = 0
  · obtain ⟨t,ht⟩ := he
    left; intro s
    simpa [ht,(Barrier.scale_pos _ s).ne'] using h.constant e s t
  exact .inr fun t hh => he ⟨t,hh⟩

theorem Invariant.incident (h : N.Invariant L A) {p : Space} (hp : p ∈ N.knots) (hl : L p = 0) :
    ∃ i j z, N.Track i j z ∧ (i = p ∨ j = p) ∧ ∀ t, L (z t) = 0 := by
  rcases lt_or_gt_of_ne (h.normal p hp hl) with hn|hn
  · obtain ⟨q,z,e⟩ := N.leaves hp
    rcases h.dichotomy e with he|he
    · exact ⟨p,q,z,e,.inl rfl,he⟩
    have hv := ((h.value p hp).tendsto.comp e.start)
    rw [hl] at hv
    exact (hn.not_ge (Barrier.goes_left (h.ode _ _ _ e) hv
      ((h.rate p hp).tendsto.comp e.start) he)).elim
  · obtain ⟨q,z,e⟩ := N.enters hp
    rcases h.dichotomy e with he|he
    · exact ⟨q,p,z,e,.inr rfl,he⟩
    have hv := ((h.value p hp).tendsto.comp e.stop)
    rw [hl] at hv
    exact (hn.not_ge (Barrier.goes_right (h.ode _ _ _ e) hv
      ((h.rate p hp).tendsto.comp e.stop) he)).elim

theorem Invariant.sided (h : N.Invariant L A)
    (hn : ∀ i j z, N.Track i j z → ¬ ∀ t, L (z t) = 0) : N.Sided L := by
  apply N.sided_of_order h.value
  · intro p hp he
    obtain ⟨i,j,z,e,_,hh⟩ := h.incident hp he
    exact hn _ _ _ e hh
  intro i j z e s t _ hs
  have hv := (h.dichotomy e).resolve_left (hn _ _ _ e)
  have hpos := mul_pos (Barrier.scale_pos (A ∘ z) s) (lt_of_le_of_ne hs (hv _).symm)
  rw [h.constant e s t] at hpos
  exact (mul_pos_iff_of_pos_left (Barrier.scale_pos _ t)).mp hpos

end Chambers.Network

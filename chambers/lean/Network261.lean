import Track261
import FourCycles.FlightSlope

/-! Vertices and trajectories in a strongly connected part of the
saddle connection graph. An oriented cut disjoint from its vertices
and crossed in only one direction by its regular arcs never meets
this part of the graph. -/
open Set Filter Relation
open scoped Topology
namespace Chambers

structure Arc (f : Coeff) (a b : Space) (z : ℝ → Space) : Prop where
  orbit : Trajectory f z
  start : Tendsto z atBot (𝓝 a)
  stop : Tendsto z atTop (𝓝 b)

def graphOn (f : Coeff) (V : Set Space) (a b : Space) : Prop :=
  a ∈ V ∧ b ∈ V ∧ edge f a b

structure Network (f : Coeff) where
  knots : Set Space
  inhabit : knots.Nonempty
  go : ∀ a ∈ knots, ∀ b ∈ knots, TransGen (graphOn f knots) a b

theorem network_of_circuit {f : Coeff} (hc : circuit f) : Nonempty (Network f) := by
  obtain ⟨p,hp⟩ := hc
  let V := {a | TransGen (edge f) p a ∧ TransGen (edge f) a p}
  have lift {a b : Space} (h : TransGen (edge f) a b) (ha : a ∈ V) (hb : b ∈ V) :
      TransGen (graphOn f V) a b := by
    induction h with
    | single h => exact .single ⟨ha,hb,h⟩
    | @tail b c h e ih =>
      have hv : b ∈ V := ⟨ha.1.trans h, (TransGen.single e).trans hb.2⟩
      exact (ih hv).tail ⟨hv,hb,e⟩
  exact ⟨⟨V,⟨p,hp,hp⟩,fun _ ha _ hb => lift (ha.2.trans hb.1) ha hb⟩⟩

namespace Network

variable {f : Coeff} (N : Network f) {a b : Space} {z : ℝ → Space}

structure Track (a b : Space) (z : ℝ → Space) : Prop extends Arc f a b z where
  left : a ∈ N.knots
  right : b ∈ N.knots

def support : Set Space := N.knots ∪ {p | ∃ a b z, N.Track a b z ∧ p ∈ range z}

theorem knot_mem (h : a ∈ N.knots) : a ∈ N.support := .inl h
theorem track_mem (h : N.Track a b z) (t : ℝ) : z t ∈ N.support :=
  .inr ⟨a,b,z,h,t,rfl⟩

theorem witness (h : graphOn f N.knots a b) : ∃ z, N.Track a b z := by
  obtain ⟨ha,hb,_,_,z,hz,hl,hr⟩ := h
  exact ⟨z,⟨hz,hl,hr⟩,ha,hb⟩

theorem leaves (h : a ∈ N.knots) : ∃ b z, N.Track a b z := by
  have H : ∀ b, TransGen (graphOn f N.knots) a b → ∃ b z, N.Track a b z := by
    intro b h
    induction h with
    | single he => exact ⟨_, N.witness he⟩
    | tail _ _ ih => exact ih
  exact H _ (N.go _ h _ h)

theorem enters (h : b ∈ N.knots) : ∃ a z, N.Track a b z := by
  cases N.go _ h _ h with
  | single he => exact ⟨_,N.witness he⟩
  | tail _ he => exact ⟨_,N.witness he⟩

theorem isSaddle (h : a ∈ N.knots) : saddle f a := by
  cases N.go _ h _ h with
  | single he => exact he.2.2.2.1
  | tail _ he => exact he.2.2.2.1

/-- Induction along the return chain turns forward persistence at a
single vertex into persistence at every vertex. -/
theorem propagate {P : Space → Prop}
    (h : ∀ a b z, N.Track a b z → P a → P b) (ha : a ∈ N.knots) (hp : P a)
    (hb : b ∈ N.knots) : P b := by
  have ht {b} (e : TransGen (graphOn f N.knots) a b) : P b := by
    induction e with
    | single he => obtain ⟨z,hz⟩ := N.witness he; exact h _ _ _ hz hp
    | tail _ he ih => obtain ⟨z,hz⟩ := N.witness he; exact h _ _ _ hz ih
  exact ht (N.go _ ha _ hb)

def Sided (L : Space → ℝ) : Prop :=
  (∀ p ∈ N.support, 0 < L p) ∨ (∀ p ∈ N.support, L p < 0)

theorem sided_of_order {L : Space → ℝ}
    (hc : ∀ a ∈ N.knots, ContinuousAt L a) (hn : ∀ a ∈ N.knots, L a ≠ 0)
    (h : ∀ a b z, N.Track a b z → ∀ s t, s < t → 0 ≤ L (z s) → 0 < L (z t)) :
    N.Sided L := by
  have h₁ {a b z} (e : N.Track a b z) (ha : 0 < L a) (t : ℝ) : 0 < L (z t) := by
    have hl := ((hc _ e.left).tendsto.comp e.start).eventually (eventually_gt_nhds ha)
    obtain ⟨s,hs,hs'⟩ := ((eventually_lt_atBot t).and hl).exists
    exact h _ _ _ e _ t hs hs'.le
  have h₂ {a b z} (e : N.Track a b z) (hb : L b < 0) (s : ℝ) : L (z s) < 0 := by
    have hr := ((hc _ e.right).tendsto.comp e.stop).eventually (eventually_lt_nhds hb)
    obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop s).and hr).exists
    exact lt_of_not_ge fun he => ht'.not_gt (h _ _ _ e s _ ht he)
  by_cases he : ∃ a ∈ N.knots, 0 < L a
  · obtain ⟨a,ha,hp⟩ := he
    have hall : ∀ b ∈ N.knots, 0 < L b := by
      intro b hb
      apply N.propagate (P:=fun a => 0 < L a) _ ha hp hb
      intro i j z h h'
      rcases lt_or_gt_of_ne (hn j h.right) with hj|hj
      · exact ((h₂ h hj 0).not_gt (h₁ h h' 0)).elim
      · exact hj
    left
    rintro q (hq|⟨a,b,z,e,t,rfl⟩)
    · exact hall q hq
    · exact h₁ e (hall _ e.left) _
  have hall : ∀ b ∈ N.knots, L b < 0 := by
    intro b hb
    rcases lt_or_gt_of_ne (hn b hb) with h|h
    · exact h
    · exact (he ⟨b,hb,h⟩).elim
  right
  rintro q (hq|⟨a,b,z,e,t,rfl⟩)
  · exact hall q hq
  · exact h₂ e (hall _ e.right) _

theorem sided_of_up {L : Space → ℝ}
    (hc : ∀ a ∈ N.knots, ContinuousAt L a) (hn : ∀ a ∈ N.knots, L a ≠ 0)
    (hd : ∀ a b z, N.Track a b z → Differentiable ℝ (L ∘ z))
    (hv : ∀ a b z, N.Track a b z → ∀ t, L (z t) = 0 → 0 < deriv (L ∘ z) t) :
    N.Sided L := by
  apply N.sided_of_order hc hn
  intro a b z e s t hst hs
  exact FourCycles.Excursion.upcross hst (fun x _ => hd _ _ _ e x)
    (fun x _ => hv _ _ _ e x) hs

theorem sided_of_down {L : Space → ℝ}
    (hc : ∀ a ∈ N.knots, ContinuousAt L a) (hn : ∀ a ∈ N.knots, L a ≠ 0)
    (hd : ∀ a b z, N.Track a b z → Differentiable ℝ (L ∘ z))
    (hv : ∀ a b z, N.Track a b z → ∀ t, L (z t) = 0 → deriv (L ∘ z) t < 0) :
    N.Sided L := by
  have h : N.Sided (fun p => -L p) := by
    apply N.sided_of_up (fun a ha => (hc _ ha).neg) (fun a ha => neg_ne_zero.mpr (hn _ ha))
      (fun _ _ _ e => (hd _ _ _ e).neg)
    intro a b z h t ht
    have he := (((hd _ _ _ h) t).hasDerivAt.neg).deriv
    change 0 < deriv (-(L ∘ z)) t
    rw [he,neg_pos]
    exact hv _ _ _ h t (neg_eq_zero.mp ht)
  rcases h with h|h
  · exact .inr fun p hp => neg_pos.mp (h _ hp)
  · exact .inl fun p hp => neg_neg_iff_pos.mp (h _ hp)

end Network
end Chambers

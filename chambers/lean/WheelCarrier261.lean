import TurnRegular261

/-! Compact circuit carriers with no positive index among their
stationary points. The focus is marked only after the carrier is
chosen. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {a b c p : Plane} {S K : Set Plane} {z : ℝ → Space} {T : ℝ}

structure Carrier (f : Coeff) (K : Set Plane) : Prop where
  size : IsCompact K
  knots : ∀ s ∈ K, vel f s = 0 → det f s < 0
  arc : ∀ p ∈ K, vel f p ≠ 0 → localArc f K p
  returns : Returns f K

theorem Carrier.avoids (h : Carrier f K) (hp : vel f p = 0) (hd : 0 < det f p) : p ∉ K :=
  fun he => hd.not_gt (h.knots p he hp)

theorem closed_carrier (h : ClosedOrbit f z T) : Carrier f (range (affine ∘ z)) := by
  let x := affine ∘ z
  let K := range x
  have hx : Continuous x := continuous_iff_continuousAt.mpr
    (fun t => (h.toTrajectory.affine_rate (h.interior t).ne').continuousAt)
  have he : K = x '' Icc 0 T := by
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨s,hs,hs'⟩ := h.periodic.exists_mem_Ico h.pos t 0
    exact ⟨s,⟨hs.1,by linarith [hs.2]⟩,congrArg affine hs'.symm⟩
  have hc : IsCompact K := by rw [he]; exact isCompact_Icc.image hx
  have hn : ∀ s ∈ K, vel f s = 0 → det f s < 0 := by
    rintro _ ⟨t,rfl⟩ he
    exact (h.toTrajectory.affine_moving (h.interior t).ne' he).elim
  have hm : ∀ p ∈ K, vel f p ≠ 0 → localArc f K p := by
    rintro _ ⟨t,rfl⟩ _
    exact at_range h.toTrajectory h.interior t
  have hb : Returns f K := by
    rintro L _ _ hd ⟨⟨_,⟨t,rfl⟩,ht⟩,_,⟨s,rfl⟩,hs⟩
    obtain ⟨a,ha,he'⟩ := h.periodic.exists_mem_Ico h.pos t (s+1)
    have hu := hd z h.toTrajectory (h.interior 0) (fun a => mem_range_self a) s a
      (by linarith [ha.1]) hs
    rw [←he'] at hu
    exact ht.not_ge hu
  exact ⟨hc,hn,hm,hb⟩

structure Passage (f : Coeff) (a b : Plane) (K : Set Plane) : Prop where
  left : a ∈ K
  right : b ∈ K
  size : IsCompact K
  knots : ∀ s ∈ K, vel f s = 0 → det f s < 0
  arc : ∀ p ∈ K, vel f p ≠ 0 → localArc f K p
  relay : ∀ L, Continuous L → noKnots f K L → NoDrop f K L →
    (∀ p ∈ K, L p < 0 → L a < 0) ∧ (∀ p ∈ K, 0 < L p → 0 < L b)

theorem Passage.returns (h : Passage f a a K) : Returns f K := by
  rintro L hc hk hd ⟨⟨p,hp,hp'⟩,q,hq,hq'⟩
  obtain ⟨hl,hr⟩ := h.relay L hc hk hd
  exact (hl p hp hp').not_gt (hr q hq hq')

theorem Passage.thenPassage (h : Passage f a b S) (g : Passage f b c K) : Passage f a c (S ∪ K) := by
  refine ⟨.inl h.left,.inr g.right,h.size.union g.size,fun s hs => hs.elim (h.knots s) (g.knots s),?_,?_⟩
  · rintro p (hp|hp) hv
    · exact (h.arc p hp hv).mono subset_union_left
    · exact (g.arc p hp hv).mono subset_union_right
  intro L hc hk hd
  obtain ⟨hl,hr⟩ := h.relay L hc (fun p hp => hk p (.inl hp))
    (fun z hz hw h' => hd z hz hw (fun t => .inl (h' t)))
  obtain ⟨gl,gr⟩ := g.relay L hc (fun p hp => hk p (.inr hp))
    (fun z hz hw h' => hd z hz hw (fun t => .inr (h' t)))
  exact ⟨fun p hp ht => hp.elim (fun hs => hl p hs ht) (fun hs => hl b h.right (gl p hs ht)),
    fun p hp ht => hp.elim (fun hs => gr b g.left (hr p hs ht)) (fun hs => gr p hs ht)⟩

theorem arc_passage {N : Network f} (hw : N.Interior)
    {u v : Space} (hz : N.Track u v z) :
    Passage f (affine u) (affine v) (insert (affine u) (insert (affine v) (range (affine ∘ z)))) := by
  have C := N.chart hw
  let x := affine ∘ z
  have hc : Continuous x := continuous_iff_continuousAt.mpr (fun t => (C.ode _ _ _ hz t).continuousAt)
  have hu := N.knot_mem hz.left
  have hv := N.knot_mem hz.right
  have ha := (C.cont _ hu).tendsto.comp hz.start
  have hb := (C.cont _ hv).tendsto.comp hz.stop
  have hu' := (C.knot _ hz.left).1
  have hv' := (C.knot _ hz.right).1
  refine ⟨.inl rfl,.inr (.inl rfl),arc_compact hc ha hb,?_,?_,?_⟩
  · rintro s (rfl|rfl|⟨t,rfl⟩) he
    · exact (C.knot _ hz.left).2
    · exact (C.knot _ hz.right).2
    · exact (hz.orbit.affine_moving (hw _ (N.track_mem hz t)).ne' he).elim
  · rintro p (rfl|rfl|⟨t,rfl⟩) hp
    · exact (hp hu').elim
    · exact (hp hv').elim
    · exact (at_range hz.orbit (fun s => hw _ (N.track_mem hz s)) t).mono (fun _ h => .inr (.inr h))
  intro L hL hn hd
  have hu₀ := hn _ (.inl rfl) hu'
  have hv₀ := hn _ (.inr (.inl rfl)) hv'
  have he (s t : ℝ) := hd z hz.orbit (hw _ (N.track_mem hz 0))
    (fun t => .inr (.inr ⟨t,rfl⟩)) s t
  have hs := (hL.tendsto (affine u)).comp ha
  have ht := (hL.tendsto (affine v)).comp hb
  have hneg (t : ℝ) (h : L (x t) < 0) : L (affine u) < 0 := by
    rcases lt_or_gt_of_ne hu₀ with hm|hm
    · exact hm
    obtain ⟨s,hst,hs'⟩ := ((eventually_lt_atBot t).and (hs.eventually (eventually_gt_nhds hm))).exists
    exact (h.not_ge (he s t hst hs')).elim
  have hpos (s : ℝ) (h : 0 < L (x s)) : 0 < L (affine v) := by
    rcases lt_or_gt_of_ne hv₀ with hm|hm
    · obtain ⟨t,hst,ht'⟩ := ((eventually_gt_atTop s).and (ht.eventually (eventually_lt_nhds hm))).exists
      exact (ht'.not_ge (he s t hst h)).elim
    · exact hm
  constructor
  · rintro p (rfl|rfl|⟨t,rfl⟩) h
    · exact h
    · obtain ⟨t,ht'⟩ := (ht.eventually (eventually_lt_nhds h)).exists
      exact hneg t ht'
    · exact hneg t h
  · rintro p (rfl|rfl|⟨t,rfl⟩) h
    · obtain ⟨t,hs'⟩ := (hs.eventually (eventually_gt_nhds h)).exists
      exact hpos t hs'
    · exact h
    · exact hpos t h

theorem passages {N : Network f} (hi : N.Interior) {a b : Space}
    (h : Relation.TransGen (graphOn f N.knots) a b) :
    ∃ K, Passage f (affine a) (affine b) K := by
  induction h with
  | single h =>
    obtain ⟨_,hz⟩ := N.witness h
    exact ⟨_,arc_passage hi hz⟩
  | tail _ he ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨_,hz⟩ := N.witness he
    exact ⟨_,hK.thenPassage (arc_passage hi hz)⟩

theorem network_carrier {N : Network f} (hi : N.Interior) {q : Space} (hq : q ∈ N.support) :
    ∃ K, Carrier f K ∧ affine q ∈ K := by
  rcases hq with hq|⟨a,b,z,hz,t,rfl⟩
  · obtain ⟨K,h⟩ := passages hi (N.go q hq q hq)
    exact ⟨K,⟨h.size,h.knots,h.arc,h.returns⟩,h.left⟩
  obtain ⟨S,hS⟩ := passages hi (N.go _ hz.right _ hz.left)
  have h := (arc_passage hi hz).thenPassage hS
  exact ⟨_,⟨h.size,h.knots,h.arc,h.returns⟩,.inl (.inr (.inr ⟨t,rfl⟩))⟩

structure Anchored (f : Coeff) (p : Plane) (K : Set Plane) : Prop extends Carrier f K where
  hit : ∃ q ∈ K, ang f (q-p) = 0

theorem carrier_of_closed (h : ClosedOrbit f z T) :
    ∃ p K, vel f p = 0 ∧ Node.Focus (jac f p) ∧ Anchored f p K := by
  obtain ⟨p,hp,hd,hs,_⟩ := h.encloses
  obtain ⟨v,hv,ha⟩ := has_root f
  obtain ⟨q,hq,he⟩ := Collar.meet hs hv
  refine ⟨_,_,hp,?_,closed_carrier h,q,hq,line_ang hv ha he⟩
  rwa [Node.Focus,trace_jac,determinant_jac]

theorem carrier_of_network {N : Network f} (hi : N.Interior) (hf : ¬badFinite f)
    (hb : ¬badInfinity f) (hp : vel f p = 0) (hd : 0 < det f p) :
    ∃ p K, vel f p = 0 ∧ Node.Focus (jac f p) ∧ Anchored f p K := by
  have C := N.chart hi
  by_contra hn
  have hc : N.Cuts f affine := by
    intro a ha hs
    have hpos : 0 < det f a := lt_of_le_of_ne hs fun he => hf ⟨a,ha,.inl he.symm⟩
    have ht : tr f a ≠ 0 := fun he => hf ⟨a,ha,.inr ⟨hpos,he⟩⟩
    by_cases hfocus : Node.Focus (jac f a)
    · obtain ⟨v,hv,hv'⟩ := has_root f
      refine ⟨v,C.strict_line a v ?_⟩
      intro q hq he
      obtain ⟨K,hK,hm⟩ := network_carrier hi hq
      exact (hn ⟨a,K,ha,hfocus,hK,_,hm,line_ang hv hv' he⟩).elim
    rw [Node.Focus,trace_jac,determinant_jac,not_lt] at hfocus
    have hv : Collar.Permitted f a := hfocus.lt_or_eq.imp_right (Collar.repeated hb hpos)
    rcases hv.dichotomy hpos ht with ⟨v,hv,hr,hh⟩|⟨v,hv⟩
    · refine ⟨v,C.invariant_line ha hpos hv ?_⟩
      intro t
      rw [Collar.sweep ha,hr,hh,mul_zero,mul_zero,add_zero]
    exact ⟨v,C.strict_line a v fun _ hq he => hv.cross ha hpos (C.outer ha hpos hq) he⟩
  exact hc.impossible C hp hd

end Chambers.Wheel

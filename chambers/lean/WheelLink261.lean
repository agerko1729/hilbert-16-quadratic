import WheelGuard261

/-! Only finitely many connecting arcs of a directed circuit are
needed. Their union with their endpoints is compact. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel

variable {f : Coeff} {a b c p : Plane} {S K : Set Plane} {z : ℝ → Space}

theorem arc_compact {x : ℝ → Plane} (hx : Continuous x)
    (ha : Tendsto x atBot (𝓝 a)) (hb : Tendsto x atTop (𝓝 b)) :
    IsCompact (insert a (insert b (range x))) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hU h
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h (mem_insert _ _))
  obtain ⟨j,hj⟩ := mem_iUnion.mp (h (mem_insert_of_mem a (mem_insert _ _)))
  obtain ⟨s,hs⟩ := eventually_atBot.mp (ha.eventually ((hU i).mem_nhds hi))
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hb.eventually ((hU j).mem_nhds hj))
  have hc : x '' Icc s t ⊆ ⋃ k, U k := by
    rintro _ ⟨k,_,rfl⟩; exact h (.inr (.inr ⟨k,rfl⟩))
  obtain ⟨A,hA⟩ := (isCompact_Icc.image hx).elim_finite_subcover U hU hc
  refine ⟨insert i (insert j A),?_⟩
  have hi' : U i ⊆ ⋃ k ∈ insert i (insert j A), U k := fun _ h =>
    mem_iUnion₂.mpr ⟨i,by simp,h⟩
  have hj' : U j ⊆ ⋃ k ∈ insert i (insert j A), U k := fun _ h =>
    mem_iUnion₂.mpr ⟨j,by simp,h⟩
  rintro _ (rfl|rfl|⟨k,rfl⟩)
  · exact hi' hi
  · exact hj' hj
  rcases le_total k s with hs'|hs'
  · exact hi' (hs k hs')
  rcases le_total t k with ht'|ht'
  · exact hj' (ht k ht')
  obtain ⟨m,hm,hm'⟩ := mem_iUnion₂.mp (hA ⟨k,⟨hs',ht'⟩,rfl⟩)
  exact mem_iUnion₂.mpr ⟨m,by simp [hm],hm'⟩

theorem localArc.mono (h : localArc f S p) (hs : S ⊆ K) : localArc f K p := by
  obtain ⟨z,hz,hw,hp,hk⟩ := h
  exact ⟨z,hz,hw,hp,fun t => hs (hk t)⟩

theorem at_range (h : Trajectory f z) (hw : ∀ t, 0 < (z t).2) (s : ℝ) :
    localArc f (range (affine ∘ z)) (affine (z s)) := by
  refine ⟨_,h.shift s,by simpa using hw s,by simp,?_⟩
  exact fun t => ⟨_,rfl⟩

structure Link (f : Coeff) (a b : Plane) (K : Set Plane) : Prop where
  left : a ∈ K
  right : b ∈ K
  size : IsCompact K
  outside : (0:Plane) ∉ K
  arc : ∀ p ∈ K, vel f p ≠ 0 → localArc f K p
  relay : ∀ L, Continuous L → noKnots f K L → NoDrop f K L →
    (∀ p ∈ K, L p < 0 → L a < 0) ∧ (∀ p ∈ K, 0 < L p → 0 < L b)

theorem Link.returns (h : Link f a a K) : Returns f K := by
  rintro L hc hk hd ⟨⟨p,hp,hp'⟩,q,hq,hq'⟩
  obtain ⟨hl,hr⟩ := h.relay L hc hk hd
  exact (hl p hp hp').not_gt (hr q hq hq')

theorem Link.thenLink (h : Link f a b S) (g : Link f b c K) : Link f a c (S ∪ K) := by
  refine ⟨.inl h.left,.inr g.right,h.size.union g.size,fun h' => h'.elim h.outside g.outside,?_,?_⟩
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

theorem arc_link {N : Network f} (hw : N.Interior) (h₀ : Node.Source f 0)
    {u v : Space} (hz : N.Track u v z) :
    Link f (affine u) (affine v) (insert (affine u) (insert (affine v) (range (affine ∘ z)))) := by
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
  · rintro (he|he|⟨t,he⟩)
    · exact C.avoids h₀.1 h₀.2.1.le hu he.symm
    · exact C.avoids h₀.1 h₀.2.1.le hv he.symm
    · exact C.avoids h₀.1 h₀.2.1.le (N.track_mem hz t) he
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

end Chambers.Wheel

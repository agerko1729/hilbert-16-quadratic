import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Topology of the chamber count

We keep the topology separate from the differential equations.
Typical choices for `X` are the open subsets of coefficient space.
For separation one can use different representatives from the target
families of the deformations. Their finite index sets need only have
the same size (one may reindex either list by an equivalence).
-/

open Set Function Filter
open scoped Topology

namespace Chambers

variable {X Y Z I L : Type*} [TopologicalSpace X]

section Counts

theorem mk_eq_of_preconnected {A : Set X} (hA : IsPreconnected A)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    ConnectedComponents.mk x = ConnectedComponents.mk y :=
  ConnectedComponents.coe_eq_coe'.2 (hA.subset_connectedComponent hy hx)

theorem mk_eq_of_joined {x y : X} (h : Joined x y) :
    ConnectedComponents.mk x = ConnectedComponents.mk y :=
  ConnectedComponents.coe_eq_coe'.2 (pathComponent_subset_component y h.symm)

theorem joined_iff_component [LocallyPathConnectedSpace X] (x y : X) :
    Joined x y ↔ ConnectedComponents.mk x = ConnectedComponents.mk y := by
  exact (connectedComponent_eq_iff_joined x y).symm.trans ConnectedComponents.coe_eq_coe.symm

/-- The dense set can exclude singular coordinate charts. This only
allows ignoring nongeneric *starting* points of deformations. -/
theorem dense_hits [LocallyConnectedSpace X] {G : Set X} (hG : Dense G)
    (c : ConnectedComponents X) :
    ∃ x ∈ G, ConnectedComponents.mk x = c := by
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨x, hx, hxy⟩ := hG.exists_mem_open
    (isOpen_connectedComponent (x := y)) (connectedComponent_nonempty (x := y))
  exact ⟨x, hx, ConnectedComponents.coe_eq_coe'.2 hxy⟩

theorem reach_surjective [LocallyConnectedSpace X] (rep : I → X)
    {G : Set X} (hG : Dense G) (reach : ∀ x ∈ G, ∃ i, Joined x (rep i)) :
    Surjective (ConnectedComponents.mk ∘ rep) := by
  intro c
  obtain ⟨x, hx, hxc⟩ := dense_hits hG c
  obtain ⟨i, hi⟩ := reach x hx
  exact ⟨i, (mk_eq_of_joined hi).symm.trans hxc⟩

/-- An upper bound does not require any target patch to be nonempty.
It suffices to reach some patch from each generic starting point. -/
theorem patch_upper [LocallyConnectedSpace X] (A : I → Set X)
    (hA : ∀ i, IsPreconnected (A i)) {G : Set X} (hG : Dense G)
    (reach : ∀ x ∈ G, ∃ i, ∃ y ∈ A i, Joined x y) :
    Nonempty (ConnectedComponents X ↪ I) := by
  have visits : ∀ c : ConnectedComponents X, ∃ i, ∃ x ∈ A i,
      ConnectedComponents.mk x = c := by
    intro c
    obtain ⟨x, hx, hxc⟩ := dense_hits hG c
    obtain ⟨i, y, hy, hxy⟩ := reach x hx
    exact ⟨i, y, hy, (mk_eq_of_joined hxy).symm.trans hxc⟩
  choose p z hz hm using visits
  refine ⟨⟨p, ?_⟩⟩
  intro a b hab
  have hb : z b ∈ A (p a) := by rw [hab]; exact hz b
  exact (hm a).symm.trans ((mk_eq_of_preconnected (hA (p a)) (hz a) hb).trans (hm b))

/-- Distinctions checked on the witnesses must be locally constant on
the entire open complement, including the nongeneric starting points. -/
theorem signature_injective (rep : I → X) (sig : X → L)
    (hs : IsLocallyConstant sig) (hd : Injective (sig ∘ rep)) :
    Injective (ConnectedComponents.mk ∘ rep) := by
  intro i j hij
  have h : rep i ∈ connectedComponent (rep j) := ConnectedComponents.coe_eq_coe'.1 hij
  exact hd (hs.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    h mem_connectedComponent)

/-- Equality of the finite bounds gives coverage by the lower-bound
witnesses, even if some of them are not inside the chosen target patches. -/
theorem coverage_of_matching_bounds [Finite I] (rep : I → X)
    (upper : Nonempty (ConnectedComponents X ↪ I))
    (lower : Injective (ConnectedComponents.mk ∘ rep)) :
    Bijective (ConnectedComponents.mk ∘ rep) := by
  obtain ⟨u⟩ := upper
  have h : Surjective (u ∘ (ConnectedComponents.mk ∘ rep)) :=
    Finite.surjective_of_injective (u.injective.comp lower)
  refine ⟨lower, ?_⟩
  intro c
  obtain ⟨i, hi⟩ := h (u c)
  exact ⟨i, u.injective hi⟩

theorem classification_of_patches [LocallyConnectedSpace X] [Finite I]
    (A : I → Set X) (hA : ∀ i, IsPreconnected (A i)) {G : Set X} (hG : Dense G)
    (reach : ∀ x ∈ G, ∃ i, ∃ y ∈ A i, Joined x y)
    (rep : I → X) (sig : X → L) (hs : IsLocallyConstant sig)
    (hd : Injective (sig ∘ rep)) :
    Nonempty (ConnectedComponents X ≃ I) :=
  ⟨(Equiv.ofBijective _ (coverage_of_matching_bounds rep
    (patch_upper A hA hG reach) (signature_injective rep sig hs hd))).symm⟩

end Counts

section Lifts

variable [TopologicalSpace Y] [PreconnectedSpace Y]

/-- Patches on the regular side of a bifurcation can be indexed by the
bifurcation locus itself. The locus need not lie in the regular set.
The compatibility hypothesis asks for a join *on the regular side*.
Contact only between the closures of the patches does not suffice. -/
theorem component_along_sides (A : Y → Set X) (hA : ∀ y, IsConnected (A y))
    (compat : ∀ y, ∀ᶠ z in 𝓝 y, ∃ u ∈ A y, ∃ v ∈ A z, Joined u v)
    {p q : Y} {a b : X} (ha : a ∈ A p) (hb : b ∈ A q) :
    ConnectedComponents.mk a = ConnectedComponents.mk b := by
  choose rep hr using fun y => (hA y).nonempty
  have hc : IsLocallyConstant (ConnectedComponents.mk ∘ rep) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [compat y] with z hz
    obtain ⟨u, hu, v, hv, hj⟩ := hz
    exact (mk_eq_of_preconnected (hA z).2 (hr z) hv).trans
      ((mk_eq_of_joined hj.symm).trans (mk_eq_of_preconnected (hA y).2 hu (hr y)))
  exact (mk_eq_of_preconnected (hA p).2 ha (hr p)).trans
    ((hc.apply_eq_of_preconnectedSpace p q).trans (mk_eq_of_preconnected (hA q).2 (hr q) hb))

/-- An open family with connected, nonempty parameter fibers over a
preconnected base is preconnected. No continuous choice of a point of the
fiber and no uniform lower bound on its size are needed. -/
theorem open_fiber_lift [TopologicalSpace Z] {S : Set (Y × Z)}
    (hS : IsOpen S) (fib : ∀ y, IsConnected {z | (y,z) ∈ S}) :
    IsPreconnected S := by
  intro u v hu hv huv hsu hsv
  let U := Prod.fst '' (S ∩ u)
  let V := Prod.fst '' (S ∩ v)
  have hU : IsOpen U := isOpenMap_fst _ (hS.inter hu)
  have hV : IsOpen V := isOpenMap_fst _ (hS.inter hv)
  have hcover : univ ⊆ U ∪ V := by
    intro y _
    obtain ⟨z, hz⟩ := (fib y).nonempty
    rcases huv hz with h | h
    · exact Or.inl ⟨(y,z), ⟨hz,h⟩, rfl⟩
    · exact Or.inr ⟨(y,z), ⟨hz,h⟩, rfl⟩
  obtain ⟨a, ha⟩ := hsu
  obtain ⟨b, hb⟩ := hsv
  obtain ⟨y, _, hyu, hyv⟩ := isPreconnected_univ U V hU hV hcover
    ⟨a.1, mem_univ _, a, ha, rfl⟩ ⟨b.1, mem_univ _, b, hb, rfl⟩
  let f : Z → Y × Z := fun z => (y,z)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  have both (t : Set (Y × Z)) (ht : y ∈ Prod.fst '' (S ∩ t)) :
      ({z | (y,z) ∈ S} ∩ f ⁻¹' t).Nonempty := by
    obtain ⟨⟨c,d⟩, hcd, he⟩ := ht
    change c = y at he
    subst c
    exact ⟨d, hcd⟩
  obtain ⟨z, hz⟩ := (fib y).2 (f ⁻¹' u) (f ⁻¹' v)
    (hu.preimage hf) (hv.preimage hf) (fun _ ht => huv ht) (both u hyu) (both v hyv)
  exact ⟨(y,z), hz⟩

end Lifts

section Unfolding

variable [TopologicalSpace Y] [PreconnectedSpace Y]

/-- The open lower envelope of the admissible positive detunings. -/
def detuningDomain (T : Set (Y × ℝ)) : Set (Y × ℝ) :=
  {p | ∃ V : Set Y, IsOpen V ∧ p.1 ∈ V ∧
    ∃ δ : ℝ, p.2 ∈ Ioo 0 δ ∧ V ×ˢ Ioo 0 δ ⊆ T}

omit [PreconnectedSpace Y] in
theorem detuningDomain_subset (T : Set (Y × ℝ)) : detuningDomain T ⊆ T := by
  rintro p ⟨V, _, hv, δ, hd, hin⟩
  exact hin ⟨hv, hd⟩

omit [PreconnectedSpace Y] in
theorem detuningDomain_open (T : Set (Y × ℝ)) : IsOpen (detuningDomain T) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨V, hV, hv, δ, hd, hin⟩
  exact mem_of_superset ((hV.prod isOpen_Ioo).mem_nhds ⟨hv,hd⟩)
    fun _ h => ⟨V, hV, h.1, δ, h.2, hin⟩

/-- The nonuniform smallness condition needed to continue a detuning.
Pointwise existence of a small interval at each parameter is insufficient. -/
def LocallyUniformDetuning (T : Set (Y × ℝ)) : Prop :=
  ∀ y : Y, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 y, ∀ t ∈ Ioo 0 δ, (z,t) ∈ T

omit [PreconnectedSpace Y] in
theorem detuningDomain_uniform {T : Set (Y × ℝ)} (h : LocallyUniformDetuning T) :
    LocallyUniformDetuning (detuningDomain T) := by
  intro y
  obtain ⟨δ, hd, hloc⟩ := h y
  obtain ⟨V, hsub, hV, hy⟩ := mem_nhds_iff.mp hloc
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hV.mem_nhds hy] with z hz
  intro t ht
  exact ⟨V, hV, hz, δ, ht, fun p hp => hsub hp.1 _ hp.2⟩

theorem detuningDomain_preconnected {T : Set (Y × ℝ)} (h : LocallyUniformDetuning T) :
    IsPreconnected (detuningDomain T) := by
  apply open_fiber_lift (detuningDomain_open T)
  intro y
  obtain ⟨δ, hd, hsub⟩ := detuningDomain_uniform h y
  obtain ⟨t, ht, ht'⟩ := exists_between hd
  refine ⟨⟨t, hsub.self_of_nhds t ⟨ht, ht'⟩⟩, ?_⟩
  apply Set.OrdConnected.isPreconnected
  constructor
  rintro a ⟨_, _, _, _, ha, _⟩ b ⟨V,hV,hy,r,hb,he⟩ c hc
  exact ⟨V, hV, hy, r, ⟨lt_of_lt_of_le ha.1 hc.1, lt_of_le_of_lt hc.2 hb.2⟩, he⟩

/-- Real analytic estimates can furnish regularity for small positive
detunings locally along a connected family of weak limits. All sufficiently
small detunings then belong to a single chamber. There is no assumption
that the limit fields are regular or that one global detuning size works. -/
theorem common_detuning_component [Nonempty Y] {U : Set X}
    (F : Y × ℝ → X) (hF : ContinuousOn F (F ⁻¹' U))
    (h : LocallyUniformDetuning (F ⁻¹' U)) :
    ∃ c : ConnectedComponents U, LocallyUniformDetuning
      {p : Y × ℝ | ∃ hp : F p ∈ U, ConnectedComponents.mk (⟨F p, hp⟩ : U) = c} := by
  let D := detuningDomain (F ⁻¹' U)
  have hDU : D ⊆ F ⁻¹' U := detuningDomain_subset _
  let f : D → U := fun p => ⟨F p, hDU p.property⟩
  have hf : Continuous f := (hF.mono hDU).domRestrict.subtype_mk _
  have hD : IsPreconnected D := detuningDomain_preconnected h
  let y₀ := Classical.arbitrary Y
  obtain ⟨δ, hd, hsub⟩ := detuningDomain_uniform h y₀
  obtain ⟨t, ht, ht'⟩ := exists_between hd
  let x₀ : D := ⟨(y₀,t), hsub.self_of_nhds t ⟨ht,ht'⟩⟩
  let : PreconnectedSpace D := Subtype.preconnectedSpace hD
  refine ⟨ConnectedComponents.mk (f x₀), ?_⟩
  intro y
  obtain ⟨r, hr, hloc⟩ := detuningDomain_uniform h y
  refine ⟨r, hr, ?_⟩
  filter_upwards [hloc] with z hz
  intro s hs
  let x : D := ⟨(z,s), hz s hs⟩
  exact ⟨hDU x.2, mk_eq_of_preconnected (isPreconnected_range hf)
    (mem_range_self x) (mem_range_self x₀)⟩

end Unfolding

end Chambers

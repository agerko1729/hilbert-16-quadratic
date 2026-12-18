import NodeTable261

/-!
# Counting the connected components of the real one-node locus

The algebraic count concerns its own subspace topology. A transfer
lemma for subsets of the cycle-discriminant complement is separate.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node

theorem goodFinite {f : Coeff} (hf : f ∈ algebraic) : ¬ badFinite f := by
  rcases hf.2 with ⟨p,hp⟩ | ⟨p,hp⟩
  · exact hp.goodFinite
  intro he
  exact hp.goodFinite (by simpa using scale_badFinite (c:= -1) (by norm_num) he)

theorem profile_persistence {Z : Set Coeff}
    (hi : ∀ f ∈ Z, ¬badInfinity f) (hf : ∀ f ∈ Z, ¬badFinite f) :
    IsLocallyConstant (fun u : Z => profile u) := by
  let q : ↥Z → ↥infinitySet := fun f => ⟨f.val,hi f.val f.2⟩
  have hq : Continuous q := continuous_subtype_val.subtype_mk _
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro u
  have hs : SimpleZeros u.val := fun p hp hd => hf u.val u.2 ⟨p,hp,.inl hd⟩
  have ht : ∀ p ∈ zeros u.val, 0 < det u.val p → tr u.val p ≠ 0 :=
    fun p hp hd ht' => hf u.val u.2 ⟨p,hp,.inr ⟨hd,ht'⟩⟩
  have ha := (hq.tendsto u).eventually ((IsLocallyConstant.iff_eventually_eq _).mp angular_const (q u))
  have hb := (continuous_subtype_val.tendsto u).eventually
    (Zeros.counts_persist ((infinity_regular_iff _).mp (hi u u.2)).1 hs ht)
  filter_upwards [ha,hb] with g hg hg'
  exact Prod.ext hg hg'

theorem component_of_joined {Z : Set Coeff} {f g : ↥Z}
    (h : JoinedIn Z f.val g.val) : ConnectedComponents.mk f = ConnectedComponents.mk g :=
  ConnectedComponents.coe_eq_coe'.mpr (pathComponent_subset_component g h.joined_subtype.symm)

def meeting (Z : Set Coeff) : Set (ConnectedComponents Z) :=
  {c | ∃ f : Z, f.val ∈ algebraic ∧ ConnectedComponents.mk f = c}

theorem count_ambient {Z : Set Coeff} (hz : algebraic ⊆ Z)
    (hp : ∀ f g : ↥Z, ConnectedComponents.mk f = ConnectedComponents.mk g → profile f = profile g) :
    (meeting Z).encard = 6 := by
  choose x hx using fun i => (region_path i).nonempty
  let y (i : Fin 6) : Z := ⟨x i,hz (region_sub i (hx i))⟩
  let H (i : Fin 6) := ConnectedComponents.mk (y i)
  have hh : Function.Injective H := by
    intro i j he
    apply signatures_inj
    rw [←profile_region (hx i),←profile_region (hx j)]
    exact hp (y i) (y j) he
  have hc : meeting Z = range H := by
    ext c
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨i,hi⟩ := covered hf
      refine ⟨i,component_of_joined ?_⟩
      exact ((region_path i).joinedIn _ (hx i) _ hi).mono ((region_sub i).trans hz)
    · rintro ⟨i,rfl⟩
      exact ⟨y i,region_sub i (hx i),rfl⟩
  rw [hc,hh.encard_range]
  simp

theorem algebraic_classify {f g : ↥algebraic} :
    ConnectedComponents.mk f = ConnectedComponents.mk g ↔ profile f = profile g := by
  constructor
  · intro he
    exact (profile_persistence (Z:=algebraic) (fun _ h => h.1) (fun _ h => goodFinite h))
      |>.apply_eq_of_isPreconnected isPreconnected_connectedComponent
        (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent
  · intro h; exact component_of_joined (joined f.2 g.2 h)

theorem algebraic_count : ENat.card (ConnectedComponents algebraic) = 6 := by
  have h : meeting algebraic = univ := by
    apply eq_univ_of_forall
    intro c
    obtain ⟨f,rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨f,f.2,rfl⟩
  have hc := count_ambient (Z:=algebraic) Subset.rfl fun _ _ he => algebraic_classify.mp he
  rwa [h,encard_univ] at hc

theorem algebraic_sub_of_source (hs : ∀ t n, Locus t n ⊆ U) : algebraic ⊆ U := by
  intro f hf
  rcases hf.2 with h|h
  · exact hs _ _ ⟨hf.1,rfl,rfl,h⟩
  · exact (neg_U _).mp (hs _ _ ⟨neg_infinity hf.1,rfl,rfl,h⟩)

theorem chamber_transfer (hs : algebraic ⊆ U) : (meeting U).encard = 6 :=
  count_ambient hs fun _ _ he => profile_eq he

end Chambers.Node

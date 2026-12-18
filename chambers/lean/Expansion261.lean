import ExactReduction261
import NoEscape261

/-! Unconditional decomposition of the actual components.
Only the numerical evaluation of the five resulting cardinals
is conditional. In the three-direction family one counts cyclic
orbits of components, without assuming the action is free. -/
open Function Set
noncomputable section
namespace Chambers.Affine

def chamberExpansion : Expansion ≃ ConnectedComponents U :=
  Equiv.ofBijective expand Capture.upper.expand_bijective

theorem count_decomposition :
    B2 = countEmpty + 4*(countOne 1 + countOne (-1)) + 2*(countTwo 1 + countTwo (-1)) :=
  Capture.upper.count

theorem empty_open : IsOpen emptySubset := Capture.upper.open_empty

/-- The parameter space is `Fin 5 → ℝ`. A point must belong to U
and have a clockwise occupied source at the origin. -/
def parameterDomain (s : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) := slice (sourceFields s Q) s

theorem domain_open (s : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) : IsOpen (parameterDomain s Q) :=
  Capture.upper.open_slice s Q

abbrev Cells (s : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) := ConnectedComponents (parameterDomain s Q)

def placeMap (s : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) : Cells s Q → CenteredComponents s Q :=
  (MarkedFamily.place_cont (H := sourceFields s Q) (σ := s)).connectedComponentsMap

theorem place_onto (s : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) : Surjective (placeMap s Q) :=
  (source_family s Q).map_surjective

theorem plus_bijective (Q : ℕ∞ × ℕ∞ → Prop) : Bijective (placeMap 1 Q) := by
  have : LocallyConnectedSpace (slice (sourceFields 1 Q) 1) := (domain_open 1 Q).locallyConnectedSpace
  exact (source_family 1 Q).one_direction rfl

def turnR (Q : ℕ∞ × ℕ∞ → Prop) : Cells (-1) Q → Cells (-1) Q :=
  ((source_family (-1) Q).act_cont stable_right).connectedComponentsMap

def turnL (Q : ℕ∞ × ℕ∞ → Prop) : Cells (-1) Q → Cells (-1) Q :=
  ((source_family (-1) Q).act_cont stable_left).connectedComponentsMap

def cyclic (Q : ℕ∞ × ℕ∞ → Prop) (x : Cells (-1) Q) : Set (Cells (-1) Q) :=
  {x,turnR Q x,turnL Q x}

theorem fiber_eq_cyclic (Q : ℕ∞ × ℕ∞ → Prop) (x y : Cells (-1) Q) :
    placeMap (-1) Q x = placeMap (-1) Q y ↔ y ∈ cyclic Q x := by
  have : LocallyConnectedSpace (slice (sourceFields (-1) Q) (-1)) :=
    (domain_open (-1) Q).locallyConnectedSpace
  obtain ⟨w,rfl⟩ := ConnectedComponents.surjective_coe x
  obtain ⟨v,rfl⟩ := ConnectedComponents.surjective_coe y
  have h := (source_family (-1) Q).three_directions rfl w v
  unfold cyclic
  rw [Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  unfold placeMap turnL turnR
  unfold parameterDomain at w v ⊢
  rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,
    Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk]
  rw [h]
  constructor
  · rintro (he|he|he)
    · exact Or.inl he.symm
    · exact Or.inr (Or.inl he.symm)
    · exact Or.inr (Or.inr he.symm)
  · rintro (he|he|he)
    · exact Or.inl he.symm
    · exact Or.inr (Or.inl he.symm)
    · exact Or.inr (Or.inr he.symm)

def cyclicSets (Q : ℕ∞ × ℕ∞ → Prop) := range (cyclic Q)

theorem cyclic_eq (Q : ℕ∞ × ℕ∞ → Prop) (x y : Cells (-1) Q) :
    placeMap (-1) Q x = placeMap (-1) Q y ↔ cyclic Q x = cyclic Q y := by
  constructor
  · intro h
    ext t
    rw [←fiber_eq_cyclic,←fiber_eq_cyclic,h]
  · intro h
    rw [fiber_eq_cyclic,h,←fiber_eq_cyclic]

theorem minus_equiv (Q : ℕ∞ × ℕ∞ → Prop) :
    Nonempty (CenteredComponents (-1) Q ≃ cyclicSets Q) := by
  classical
  choose v hv using place_onto (-1) Q
  let g : CenteredComponents (-1) Q → cyclicSets Q := fun x =>
    ⟨cyclic Q (v x),v x,rfl⟩
  have hi : Injective g := by
    intro x y h
    have he := (cyclic_eq Q (v x) (v y)).2 (congrArg Subtype.val h)
    rwa [hv,hv] at he
  have hs : Surjective g := by
    rintro ⟨_,x,rfl⟩
    refine ⟨placeMap (-1) Q x,Subtype.ext ?_⟩
    exact (cyclic_eq Q _ x).1 (hv _)
  exact ⟨Equiv.ofBijective g ⟨hi,hs⟩⟩

def plusCount (Q : ℕ∞ × ℕ∞ → Prop) : Cardinal := Cardinal.mk (Cells 1 Q)
def minusCount (Q : ℕ∞ × ℕ∞ → Prop) : Cardinal := Cardinal.mk (cyclicSets Q)

theorem count_minus (Q : ℕ∞ × ℕ∞ → Prop) :
    Cardinal.mk (CenteredComponents (-1) Q) = minusCount Q :=
  Cardinal.mk_congr (minus_equiv Q).some

theorem count_plus (Q : ℕ∞ × ℕ∞ → Prop) :
    Cardinal.mk (CenteredComponents 1 Q) = plusCount Q :=
  Cardinal.mk_congr (Equiv.ofBijective _ (plus_bijective Q)).symm

theorem normalized_count : B2 =
    countEmpty + 4*(plusCount equalCounts + minusCount equalCounts) +
      2*(plusCount unequalCounts + minusCount unequalCounts) := by
  rw [count_decomposition]
  simp only [countOne,countTwo,count_plus,count_minus]

/-- The remaining numerical obligations are all about specified
sets of real coefficients or normalized parameters. -/
theorem exact_of_normalized (e : countEmpty = 39)
    (p₁ : plusCount equalCounts = 13) (m₁ : minusCount equalCounts = 34)
    (p₂ : plusCount unequalCounts = 9) (m₂ : minusCount unequalCounts = 8) : ExactCount := by
  rw [ExactCount,normalized_count,e,p₁,m₁,p₂,m₂]
  norm_num

end Chambers.Affine

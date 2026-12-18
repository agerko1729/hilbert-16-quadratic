import BautinEight261

/-! Distinct strong components accumulating in the saturated
sector require distinct connected components of the cleared locus. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin
variable {x y : Cleared} {a b : ConnectedComponents U}

theorem assigned (ha : Attached a x.val) (hb : Attached b y.val)
    (he : ConnectedComponents.mk x=ConnectedComponents.mk y) : a=b := by
  obtain ⟨i,hi⟩ := covered x.property
  obtain ⟨j,hj⟩ := covered y.property
  rw [(chosen_iff i hi).mp ha,(chosen_iff j hj).mp hb]
  let S := Subtype.val '' connectedComponent y
  have hs : IsPreconnected S := isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hg : ∀ p∈S, PathGerm Lane p := by
    rintro _ ⟨p,_,rfl⟩;exact local_lane p.property
  have h₁ : x.val∈S := ⟨x,ConnectedComponents.coe_eq_coe'.mp he,rfl⟩
  have h₂ : y.val∈S := ⟨y,mem_connectedComponent,rfl⟩
  unfold chosen
  congr 1
  exact wall_selection hs Subset.rfl hg h₁ h₂ ((cap_selects i).choose_spec _ hi) ((cap_selects j).choose_spec _ hj)

theorem cleared_lower : Cardinal.mk attached≤Cardinal.mk (ConnectedComponents Cleared) := by
  have hv : ∀ c : attached, ∃ z : Cleared, Attached c.val z.val := by
    rintro ⟨c,z,hz,hc⟩
    exact ⟨⟨z,hz⟩,hc⟩
  choose z hz using hv
  have hi : Function.Injective (ConnectedComponents.mk ∘ z) :=
    fun _ _ he => Subtype.ext (assigned (hz _) (hz _) he)
  exact Cardinal.mk_le_of_injective hi

theorem attains {z : Mark} {P : U → Prop} (hz : z∈Cleared)
    (h : ∃ᶠ w in 𝓝 z, ∃ hw : w∈Lane, P (drop ⟨w,hw⟩)) :
    ∃ x : U, ConnectedComponents.mk x∈attached ∧ P x := by
  obtain ⟨i,hi⟩ := covered hz
  obtain ⟨w,⟨hw,h₁⟩,h₂⟩ := (h.and_eventually (chosen_near i hi)).exists
  exact ⟨drop ⟨w,hw⟩,⟨z,hz,(chosen_iff i hi).mpr (h₂ hw)⟩,h₁⟩

end Chambers.Bautin

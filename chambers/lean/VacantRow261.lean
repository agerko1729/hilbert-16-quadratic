import EmptySingle261

/-! Vacant components refined by equilibrium profile. -/
open Set
noncomputable section
namespace Chambers

def vacantRow (r : Profile) : Set (ConnectedComponents U) :=
  {c | ∃ f : U, Wheel.NoOrbit f ∧ profile f = r ∧ ConnectedComponents.mk f = c}

theorem vacantRow_iff (r : Profile) (f : U) : ConnectedComponents.mk f ∈ vacantRow r ↔
    Wheel.NoOrbit f ∧ profile f = r := by
  constructor
  · rintro ⟨g,hn,hg,he⟩
    exact ⟨(noOrbit_eq he).mp hn,(profile_eq he).symm.trans hg⟩
  · exact fun h => ⟨f,h.1,h.2,rfl⟩

theorem vacantRow_disjoint {r s : Profile} (h : r ≠ s) : Disjoint (vacantRow r) (vacantRow s) := by
  apply Set.disjoint_left.mpr
  rintro c ⟨f,_,hf,rfl⟩ hj
  exact h (hf.symm.trans ((vacantRow_iff s f).mp hj).2)

theorem vacantRow_sub (r : Profile) : vacantRow r ⊆ emptyWith (toConfig r).1 := by
  rintro c ⟨f,hf,he,rfl⟩
  exact ⟨f,hf,by rw [config,he],rfl⟩

theorem vacantRow_single {r : Profile} (g : U) (h : Wheel.NoOrbit g) (hr : profile g = r)
    (he : ∀ f : U, Wheel.NoOrbit f → profile f = r → JoinedIn U f.val g.val) :
    vacantRow r = {ConnectedComponents.mk g} := by
  apply Subset.antisymm
  swap; exact singleton_subset_iff.mpr ⟨g,h,hr,rfl⟩
  rintro c ⟨f,hf,hr,rfl⟩
  exact Node.component_of_joined (he f hf hr)

def Affine.emptyRow (r : Profile) : Set (ConnectedComponents Affine.emptySubset) :=
  {c | ∃ f : Affine.emptySubset, profile f = r ∧ ConnectedComponents.mk f = c}

theorem Affine.emptyRow_image (r : Profile) :
    emptyMap_cont.connectedComponentsMap '' emptyRow r = vacantRow r := by
  ext c
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    rw [Continuous.connectedComponentsMap_mk]
    exact ⟨emptyMap f,(noOrbit_iff_empty f.2.1).mpr f.2,hf,rfl⟩
  · rintro ⟨f,hn,hf,rfl⟩
    let g : emptySubset := ⟨f.val,(noOrbit_iff_empty f.2).mp hn⟩
    exact ⟨_,⟨g,hf,rfl⟩,emptyMap_cont.connectedComponentsMap_mk g⟩

theorem Affine.emptyRow_encard (r : Profile) : (emptyRow r).encard = (vacantRow r).encard := by
  rw [←emptyRow_image,emptyMap_injective.encard_image]

end Chambers

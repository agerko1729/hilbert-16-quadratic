module

public import FourCycles.BarrierPersistence
public import FourCycles.FourLower

@[expose] public section

/-!
# A neighborhood of the Shi witness with four cycles

Keep the two horizontal rays fixed while perturbing all coefficients.
Each primary cycle meets the first ray only once, at distance below
`Data.R`. The second ray is a subset of the first at distances above one.
This separates the cycles without tracking either equilibrium.
-/

namespace FourCycles.Shi
open Set Filter Rotation Barriers
open scoped Topology
noncomputable section

private theorem nearby_primary :
    ∀ᶠ c in 𝓝 (Flow.coefficients field),
      3 ≤ {Γ ∈ (Flow.field c).cycles | ∃ x ∈ Ioo 0 Data.R, Γ ∩ ray = {(x,0)}}.encard := by
  rw [← exact_jet]
  apply Data.persistent_lower_bound (h := 3) (s := -1) song_good (by norm_num)
  intro i hi
  interval_cases i
  · simpa [level] using song_oval1
  · simpa [level] using song_oval2
  · simpa [level] using song_oval3
  · simpa [level, show (-1:ℝ)^3 = -1 by norm_num] using song_oval4

private theorem nearby_secondary :
    ∀ᶠ c in 𝓝 (Flow.coefficients field),
      ∃ Γ ∈ (Flow.field c).cycles, ∃ x : ℝ, 1 < x ∧ (x,0) ∈ Γ := by
  have he : field.about (1,0) = shifted := by
    simp [Field.about,offset,field,shifted,Poly.dx,Poly.dy,Poly.eval]
    and_intros <;> ring
  have h := persistent_cycle_of_section he compact_K turns inward shifted_zero
    (by norm_num [r]) (by norm_num [r,roof]) section_left section_right
  filter_upwards [h] with c hc
  obtain ⟨Γ,hΓ,x,hx,hcross⟩ := hc
  have hpt : launch (1,0) x ∈ Γ ∩ markRay (1,0) := by rw [hcross]; exact mem_singleton _
  refine ⟨Γ,hΓ,1+x,lt_add_of_pos_right 1 ((show 0 < r by norm_num [r]).trans hx.1),?_⟩
  simpa [launch] using hpt.1

/-- The concrete witness itself is an interior point of the set of
twelve-coefficient fields with at least four distinct isolated orbits. -/
theorem persistent_four_cycles :
    ∀ᶠ c in 𝓝 (Flow.coefficients field), 4 ≤ (Flow.field c).cycles.encard := by
  filter_upwards [nearby_primary,nearby_secondary] with c hp hs
  obtain ⟨Γ,hΓ,x,hx,hpt⟩ := hs
  let S := {γ ∈ (Flow.field c).cycles | ∃ y ∈ Ioo 0 Data.R, γ ∩ ray = {(y,0)}}
  have hdis : Disjoint S {Γ} := by
    rw [disjoint_singleton_right]
    rintro ⟨_,y,hy,he⟩
    have hh : (x,0) ∈ Γ ∩ ray := ⟨hpt,zero_lt_one.trans hx,rfl⟩
    rw [he,mem_singleton_iff] at hh
    have hxy : x = y := congrArg Prod.fst hh
    exact (hx.trans_eq hxy).not_ge (hy.2.trans (by norm_num [Data.R])).le
  calc
    4 = (3 : ℕ∞) + 1 := by norm_num
    _ ≤ S.encard + ({Γ} : Set Orbit).encard := add_le_add hp (by simp)
    _ = (S ∪ {Γ}).encard := (encard_union_eq hdis).symm
    _ ≤ (Flow.field c).cycles.encard :=
      encard_le_encard (union_subset (fun _ h => h.1) (singleton_subset_iff.mpr hΓ))

end
end FourCycles.Shi

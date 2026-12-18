import Index261
import Directions261
import Profiles261

/-! Exhaustion of the equilibrium configurations in the chamber
table. Several chambers can have the same equilibrium configuration. -/
open Set
namespace Chambers

/-- Table columns p,s,n, in the order used in the paper. -/
abbrev Config := ℕ × ℕ × ℕ

def toConfig (r : Profile) : Config := (r.2.2.1 + r.2.2.2, r.2.1, r.1)

noncomputable def config (f : Coeff) : Config := toConfig (profile f)

def positiveConfigs : Finset Config :=
  {(1,3,3),(2,0,1),(3,1,1),(1,1,1),(2,2,1),(1,1,3),(2,2,3),(2,0,3),(3,1,3)}

def configs : Finset Config :=
  insert (0,0,1) (insert (0,0,3) (insert (0,2,3) positiveConfigs))

def allProfiles : Finset Profile := configs.biUnion fun c =>
  (Finset.range (c.1+1)).image (fun k => (c.2.2,c.2.1,k,c.1-k))

theorem angularTag_cases (f : Coeff) : angularTag f = 1 ∨ angularTag f = 3 := by
  unfold angularTag Binary.angularClass
  split <;> simp

theorem leadingTag_cases (f : Coeff) :
    leadingTag f = -2 ∨ leadingTag f = 0 ∨ leadingTag f = 2 := by
  unfold leadingTag Binary.leadingClass
  split
  · split <;> simp
  · simp

theorem config_eq {a b : ↥U} (he : ConnectedComponents.mk a = ConnectedComponents.mk b) :
    config a = config b := congrArg toConfig (profile_eq he)

private theorem config_limits {p s n : ℕ} {d : ℤ}
    (h₁ : p+s ≤ 4) (h₂ : (p:ℤ)-s = d) (hn : n = 1 ∨ n = 3)
    (hd : d = -2 ∨ d = 0 ∨ d = 2) (he : d = -2 → n = 3) :
    (p,s,n) ∈ configs := by
  rcases hn with rfl | rfl <;>
    simp [configs,positiveConfigs] <;> omega

theorem config_mem {f : Coeff} (hf : f ∈ U) : config f ∈ configs := by
  obtain ⟨h₁,h₂⟩ := Zeros.profile_index hf
  change ((Zeros.sources f).ncard + (Zeros.sinks f).ncard, (Zeros.saddles f).ncard,
    angularTag f) ∈ configs
  apply config_limits h₁ (d:=leadingTag f) (by omega) (angularTag_cases f) (leadingTag_cases f)
  intro h
  change (if 0 < delta f then 3 else 1) = 3
  rw [ite_eq_left (negative_delta_pos f h)]

theorem config_mem_positive {f : Coeff} (hf : f ∈ U) (hp : 0 < (config f).1) :
    config f ∈ positiveConfigs := by
  have hh := config_mem hf
  simp only [configs,Finset.mem_insert] at hh
  rcases hh with h|h|h|h
  · simp [h] at hp
  · simp [h] at hp
  · simp [h] at hp
  · exact h

theorem profile_mem {f : Coeff} (hf : f ∈ U) : profile f ∈ allProfiles := by
  apply Finset.mem_biUnion.mpr
  refine ⟨config f, config_mem hf, Finset.mem_image.mpr ?_⟩
  unfold config
  generalize profile f = u
  rcases u with ⟨n,s,k,l⟩
  exact ⟨k,by simp [toConfig],by simp [toConfig]⟩

theorem positiveConfigs_card : positiveConfigs.card = 9 := by decide +kernel
theorem configs_card : configs.card = 12 := by decide +kernel

set_option maxRecDepth 8192 in
theorem allProfiles_card : allProfiles.card = 29 := by decide +kernel

end Chambers

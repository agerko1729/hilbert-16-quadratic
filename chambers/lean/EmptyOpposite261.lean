import HyperCover261

/-! Exactly six vacant chambers with one source and one
sink. This includes both possible angular profiles and both
possible saddle counts. -/
open Set
noncomputable section
namespace Chambers.Duet.Hyper
open Chambers.Chart

def forward : U := ⟨small,easy_small.regular⟩
def plus : U := ⟨reversed 1,unitOne.valid.nodes.regular⟩
def minus : U := ⟨reversed (-1),unitNeg.valid.nodes.regular⟩

theorem empty_high : (vacantRow (3,0,1,1)).encard = 1 := by
  let g : U := ⟨large,easy_large.regular⟩
  have hs : vacantRow (3,0,1,1) = {ConnectedComponents.mk g} := by
    apply vacantRow_single g easy_large.vacant large_profile
    intro f hv he
    rcases exhaust f.2 hv he with hs|hs|⟨a,ha,hs⟩
    · exact hs
    · have hh := he.symm.trans ((joined_profile hs).trans small_profile)
      simp at hh
    have hh := he.symm.trans ((joined_profile hs).trans ha.reverse_profile)
    simp at hh
  rw [hs,encard_singleton]

theorem low_eq : vacantRow (3,2,1,1) =
    {ConnectedComponents.mk forward,ConnectedComponents.mk plus,ConnectedComponents.mk minus} := by
  apply Subset.antisymm
  · rintro c ⟨f,hv,he,rfl⟩
    rcases exhaust f.2 hv he with hs|hs|⟨a,ha,hs⟩
    · have hh := he.symm.trans ((joined_profile hs).trans large_profile)
      simp at hh
    · exact .inl (Node.component_of_joined hs)
    rcases ha with rfl|rfl
    · exact .inr (.inl (Node.component_of_joined hs))
    exact .inr (.inr (Node.component_of_joined hs))
  rintro c (rfl|rfl|rfl)
  · exact ⟨forward,easy_small.vacant,small_profile,rfl⟩
  · exact ⟨plus,unitOne.valid.nodes.vacant,unitOne.reverse_profile,rfl⟩
  exact ⟨minus,unitNeg.valid.nodes.vacant,unitNeg.reverse_profile,rfl⟩

theorem empty_low : (vacantRow (3,2,1,1)).encard = 3 := by
  have h₁ : ink forward = 0 := small_label
  have h₂ : ink plus = 1 := by change ink (reversed 1) = 1; rw [unitOne.reverse_label]; norm_num
  have h₃ : ink minus = 2 := by change ink (reversed (-1)) = 2; rw [unitNeg.reverse_label]; norm_num
  have hp : ConnectedComponents.mk forward ∉ ({ConnectedComponents.mk plus,ConnectedComponents.mk minus} : Set _) := by
    rintro (h|h)
    · have h := ink_eq h; omega
    have h := ink_eq (mem_singleton_iff.mp h); omega
  have hq : ConnectedComponents.mk plus ≠ ConnectedComponents.mk minus := by
    intro h; have h := ink_eq h; omega
  rw [low_eq,encard_insert_of_notMem hp,encard_pair hq]
  norm_num

theorem exactly_four : (vacantRow (3,0,1,1) ∪ vacantRow (3,2,1,1)).encard = 4 := by
  rw [encard_union_eq (vacantRow_disjoint (by decide)),empty_high,empty_low]
  norm_num

end Chambers.Duet.Hyper

namespace Chambers.Duet

def emptyOpposite : Set (ConnectedComponents U) :=
  {c | ∃ f : U, Wheel.NoOrbit f ∧ (Zeros.sources f).ncard = 1 ∧
    (Zeros.sinks f).ncard = 1 ∧ ConnectedComponents.mk f = c}

theorem emptyOpposite_eq : emptyOpposite = (vacantRow (1,0,1,1) ∪ vacantRow (1,2,1,1)) ∪
    (vacantRow (3,0,1,1) ∪ vacantRow (3,2,1,1)) := by
  have hs (a b : ℕ) : vacantRow (a,b,1,1) ⊆ emptyOpposite := by
    rintro _ ⟨f,hv,hp,rfl⟩
    exact ⟨f,hv,congrArg (fun r => r.2.2.1) hp,congrArg (fun r => r.2.2.2) hp,rfl⟩
  apply Subset.antisymm _ (union_subset (union_subset (hs _ _) (hs _ _)) (union_subset (hs _ _) (hs _ _)))
  rintro _ ⟨f,hv,hp,hq,rfl⟩
  have he : (Zeros.saddles f).ncard = 0 ∨ (Zeros.saddles f).ncard = 2 := by
    have ht := Zeros.profile_index f.2
    have hl := leadingTag_cases f
    omega
  have h (a b : ℕ) (ha : angularTag f = a) (hb : (Zeros.saddles f).ncard = b) :
      ConnectedComponents.mk f ∈ vacantRow (a,b,1,1) :=
    ⟨f,hv,by simp [profile,Zeros.counts,ha,hb,hp,hq],rfl⟩
  rcases angularTag_cases f with ha|ha <;> rcases he with hb|hb
  · exact .inl (.inl (h _ _ ha hb))
  · exact .inl (.inr (h _ _ ha hb))
  · exact .inr (.inl (h _ _ ha hb))
  exact .inr (.inr (h _ _ ha hb))

theorem exactly_six_opposite : emptyOpposite.encard = 6 := by
  have hd : Disjoint (vacantRow (1,0,1,1) ∪ vacantRow (1,2,1,1))
      (vacantRow (3,0,1,1) ∪ vacantRow (3,2,1,1)) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨vacantRow_disjoint (by decide),vacantRow_disjoint (by decide)⟩,
      ⟨vacantRow_disjoint (by decide),vacantRow_disjoint (by decide)⟩⟩
  rw [emptyOpposite_eq,encard_union_eq hd,exactly_two_one_direction,Hyper.exactly_four]
  norm_num

end Chambers.Duet

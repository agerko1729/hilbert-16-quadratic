import EmptyOpposite261

/-! All vacant chambers having at most one source and at
most one sink, with unrestricted numbers of saddles or
angular directions. -/
open Set
noncomputable section
namespace Chambers

def emptyFirst : Set (ConnectedComponents U) :=
  {c | ∃ f : U, Wheel.NoOrbit f ∧ (Zeros.sources f).ncard ≤ 1 ∧
    (Zeros.sinks f).ncard ≤ 1 ∧ ConnectedComponents.mk f = c}

theorem emptyFirst_eq : emptyFirst = (emptyWith 0 ∪ emptyWith 1) ∪ Duet.emptyOpposite := by
  ext c
  constructor
  · rintro ⟨f,hn,hp,hq,hc⟩
    have he : (config f).1 = (Zeros.sources f).ncard + (Zeros.sinks f).ncard := rfl
    by_cases h₀ : (config f).1 = 0
    · exact .inl (.inl ⟨f,hn,h₀,hc⟩)
    by_cases h₁ : (config f).1 = 1
    · exact .inl (.inr ⟨f,hn,h₁,hc⟩)
    exact .inr ⟨f,hn,by omega,by omega,hc⟩
  rintro ((⟨f,hn,hp,hc⟩|⟨f,hn,hp,hc⟩)|⟨f,hn,hp,hq,hc⟩)
  · change (Zeros.sources f).ncard + (Zeros.sinks f).ncard = 0 at hp
    exact ⟨f,hn,by omega,by omega,hc⟩
  · change (Zeros.sources f).ncard + (Zeros.sinks f).ncard = 1 at hp
    exact ⟨f,hn,by omega,by omega,hc⟩
  exact ⟨f,hn,hp.le,hq.le,hc⟩

theorem exactly_fifteen_empty_first : emptyFirst.encard = 15 := by
  have hs : Duet.emptyOpposite ⊆ emptyWith 2 := by
    rintro _ ⟨f,hn,hp,hq,hc⟩
    refine ⟨f,hn,?_,hc⟩
    change (Zeros.sources f).ncard + (Zeros.sinks f).ncard = 2
    omega
  have hd : Disjoint (emptyWith 0 ∪ emptyWith 1) (emptyWith 2) :=
    disjoint_union_left.mpr ⟨emptyWith_disjoint (by decide),emptyWith_disjoint (by decide)⟩
  rw [emptyFirst_eq,encard_union_eq (hd.mono_right hs),exactly_nine_empty_small,Duet.exactly_six_opposite]
  norm_num

end Chambers

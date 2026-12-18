import PairColor261
noncomputable section
namespace Chambers.Pairs
open Chambers.Signs
theorem color11 : full (F (2,-2,1),0) (Signs.triple np np sm) := by
  apply full3
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  · norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]
  · norm_num [L,n,c,h]
  intro z hz he
  norm_num [L,n,c,h] at he
  have h₁ : 264574/100000 < z := by nlinarith
  have h₂ : z < 264577/100000 := by nlinarith
  norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
  repeat' constructor
  all_goals nlinarith only [he,h₁,h₂]

theorem color12 : full (F (0,-1,3/2),0) (Signs.triple np nm sm) := by
  apply full3
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  · norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]
  · norm_num [L,n,c,h]
  intro z hz he
  norm_num [L,n,c,h] at he
  have h₁ : 115469/100000 < z := by nlinarith
  have h₂ : z < 115472/100000 := by nlinarith
  norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
  repeat' constructor
  all_goals nlinarith only [he,h₁,h₂]

theorem color13 : full (F (-3/4,0,-1/2),0) (Signs.triple sm np nm) := by
  apply full3
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  · norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]
  · norm_num [L,n,c,h]
  intro z hz he
  norm_num [L,n,c,h] at he
  have h₁ : 57734/100000 < z := by nlinarith
  have h₂ : z < 57737/100000 := by nlinarith
  norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
  repeat' constructor
  all_goals nlinarith only [he,h₁,h₂]

theorem color14 : full (F (-1,2,1/2),0) (Signs.triple np sm sp) := by
  apply full3
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  · norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]
  · norm_num [L,n,c,h]
  intro z hz he
  norm_num [L,n,c,h] at he
  have h₁ : 238046/100000 < z := by nlinarith
  have h₂ : z < 238049/100000 := by nlinarith
  norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
  repeat' constructor
  all_goals nlinarith only [he,h₁,h₂]

theorem color15 : full (F (-1,0,-1),0) (Signs.triple sm sp nm) := by
  apply full3
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  · norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]
  · norm_num [L,n,c,h]
  intro z hz he
  norm_num [L,n,c,h] at he
  have h₁ : 57734/100000 < z := by nlinarith
  have h₂ : z < 57737/100000 := by nlinarith
  norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
  repeat' constructor
  all_goals nlinarith only [he,h₁,h₂]

end Chambers.Pairs

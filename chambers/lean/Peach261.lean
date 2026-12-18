import PairColor261
noncomputable section
namespace Chambers.Pairs
open Chambers.Signs
theorem color16 : full (F (2,3,-1),0) (Signs.triple sm np sp) := by
  apply full3
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  · norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]
  · norm_num [L,n,c,h]
  intro z hz he
  norm_num [L,n,c,h] at he
  have h₁ : 230939/100000 < z := by nlinarith
  have h₂ : z < 230942/100000 := by nlinarith
  norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
  repeat' constructor
  all_goals nlinarith only [he,h₁,h₂]

theorem color17 : full (F (-3/2,-1,-1/4),0) (Signs.triple sm sp np) := by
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

theorem color18 : full (F (2/3,1/5,1/2),0) (Signs.triple sp nm sm) := by
  apply full3
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  · norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]
  · norm_num [L,n,c,h]
  intro z hz he
  norm_num [L,n,c,h] at he
  have h₁ : 53332/100000 < z := by nlinarith
  have h₂ : z < 53335/100000 := by nlinarith
  norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
  repeat' constructor
  all_goals nlinarith only [he,h₁,h₂]

end Chambers.Pairs

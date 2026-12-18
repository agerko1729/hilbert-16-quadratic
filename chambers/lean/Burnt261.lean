import PairColor261
noncomputable section
namespace Chambers.Pairs
open Chambers.Signs
theorem color01 : full (F (0,1,-1/2),0) (Signs.triple nm np np) := by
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

theorem color02 : full (F (0,0,1/3),0) (Signs.triple np nm nm) := by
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

theorem color09 : full (F (0,0,1),0) (Signs.triple np nm sm) := by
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

theorem color10 : full (F (-1/5,-2,-1/5),0) (Signs.triple nm sp np) := by
  apply full3
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  · norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]
  · norm_num [L,n,c,h]
  intro z hz he
  norm_num [L,n,c,h] at he
  have h₁ : 201658/100000 < z := by nlinarith
  have h₂ : z < 201661/100000 := by nlinarith
  norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
  repeat' constructor
  all_goals nlinarith only [he,h₁,h₂]

end Chambers.Pairs

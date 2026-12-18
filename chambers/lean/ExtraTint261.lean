import PairColor261
noncomputable section
namespace Chambers.Pairs
open Chambers.Signs
theorem color19 : full (F (-20/121,-512/213,-1/104),0) (Signs.triple nm np np) := by
  apply full3
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  · norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]
  · norm_num [L,n,c,h]
  intro z hz he
  norm_num [L,n,c,h] at he
  have h₁ : 241794/100000 < z := by nlinarith
  have h₂ : z < 241797/100000 := by nlinarith
  norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
  repeat' constructor
  all_goals nlinarith only [he,h₁,h₂]

theorem color20 : full (F (-15/17,17/16,1/12),0) (Signs.triple np nm sp) := by
  apply full3
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  · norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]
  · norm_num [L,n,c,h]
  intro z hz he
  norm_num [L,n,c,h] at he
  have h₁ : 144471/100000 < z := by nlinarith
  have h₂ : z < 144474/100000 := by nlinarith
  norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
  repeat' constructor
  all_goals nlinarith only [he,h₁,h₂]

end Chambers.Pairs

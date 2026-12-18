import PairColor261
noncomputable section
namespace Chambers.Pairs
open Chambers.Signs
theorem color03 : full (F (-5,-1,3/17),0) (single sp) := by
  apply solo (u:=(1,0))
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  apply across
  norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]

theorem color04 : full (F (-4,-2,1),0) (single sp) := by
  apply solo (u:=(1,0))
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  apply across
  norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]

theorem color05 : full (F (3,1,-1),0) (single nm) := by
  apply solo (u:=(1,0))
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  apply across
  norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]

theorem color06 : full (F (-6,-1/3,1/5),0) (single np) := by
  apply solo (u:=(1,0))
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  apply across
  norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]

theorem color07 : full (F (2,2/5,-1/3),0) (single nm) := by
  apply solo (u:=(1,0))
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  apply across
  norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]

theorem color08 : full (F (-6,-4/5,1/2),0) (single np) := by
  apply solo (u:=(1,0))
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,Binary.resultant,F,h,n,d,u,c]))
    · norm_num [delta,Binary.delta,F,h,n,d,u,c]
  · norm_num [angularTag,Binary.angularClass,Binary.delta,F,h,n,d,u,c]
  apply across
  norm_num [signs,sign,h,n,d,u,c,np,nm,sm,sp]

end Chambers.Pairs

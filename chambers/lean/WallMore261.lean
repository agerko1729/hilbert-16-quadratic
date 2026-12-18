import DoubleSector261
open Set
noncomputable section
namespace Chambers.Double.Witness
theorem row16 : Clean (2,2,4,1) (1,2,2,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{point 2 2 4,point 2 2 (-1)},{(1,0)},∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 2 2 4 1 u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = 4 ∨ r = (-1) :=
            two_other (a:=2) (b:=2) (c:=4) (μ:=1) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 2 2 4 1 2 (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ (2:ℝ); norm_num

theorem row17 : Clean (89,-96,27,21) (3,2,2,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{point 89 (-96) (3/11),point 89 (-96) (-9/8)},{(1,0)},∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 89 (-96) 27 21 u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = (3/11) ∨ r = (-9/8) :=
            two_other (a:=89) (b:=(-96)) (c:=27) (μ:=21) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 89 (-96) 27 21 (-1) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ ((-1):ℝ); norm_num

end Chambers.Double.Witness

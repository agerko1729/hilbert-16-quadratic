import ShearTable261
open Set
noncomputable section
namespace Chambers.Double.Witness
theorem row12 : Clean (4,0,2,-5) (3,2,1,1) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{point 4 0 (1/3),point 4 0 (-2)},∅,{(1,0)},?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 4 0 2 (-5) u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = (1/3) ∨ r = (-2) :=
            two_other (a:=4) (b:=0) (c:=2) (μ:=(-5)) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 4 0 2 (-5) (-1) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ ((-1):ℝ); norm_num

theorem row13 : Clean (5,40,33,-11) (3,2,1,1) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{point 5 40 (33/4),point 5 40 (-1)},∅,{(1,0)},?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 5 40 33 (-11) u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = (33/4) ∨ r = (-1) :=
            two_other (a:=5) (b:=40) (c:=33) (μ:=(-11)) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 5 40 33 (-11) (-4) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    left; norm_num [fieldAt,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient,secant]

theorem row14 : Clean (4,28,13,10) (3,2,2,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{point 4 28 13,point 4 28 (-1/3)},{(1,0)},∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 4 28 13 10 u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = 13 ∨ r = (-1/3) :=
            two_other (a:=4) (b:=28) (c:=13) (μ:=10) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 4 28 13 10 1 (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ (1:ℝ); norm_num

theorem row15 : Clean (3,-32,-39,3) (3,2,2,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{point 3 (-32) (-3/2),point 3 (-32) (-13)},{(1,0)},∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 3 (-32) (-39) 3 u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = (-3/2) ∨ r = (-13) :=
            two_other (a:=3) (b:=(-32)) (c:=(-39)) (μ:=3) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 3 (-32) (-39) 3 (-9) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    left; norm_num [fieldAt,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient,secant]

end Chambers.Double.Witness

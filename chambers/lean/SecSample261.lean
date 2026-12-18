import ShearTable261

open Set
noncomputable section
namespace Chambers.Double.Witness

theorem row0 : Clean (2,-1,-1,1) (1,0,2,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨∅,{(1,0)},∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 2 (-1) (-1) 1 u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · exact (no_other (a:=2) (b:=(-1)) (c:=(-1)) (μ:=1) (by norm_num) hr).elim
      all_goals simp only [forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 2 (-1) (-1) 1 (-2) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ ((-2):ℝ); norm_num

theorem row1 : Clean (0,1,1,-1) (1,1,1,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{(1,0)},∅,∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 0 1 1 (-1) u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · exact (no_other (a:=0) (b:=1) (c:=1) (μ:=(-1)) (by norm_num) hr).elim
      all_goals simp only [forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 0 1 1 (-1) 3 (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ (3:ℝ); norm_num

theorem row2 : Clean (2,-3,0,2) (1,1,2,1) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{point 2 (-3) 0},{(1,0)},{point 2 (-3) (-1)},?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 2 (-3) 0 2 u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = 0 ∨ r = (-1) :=
            two_other (a:=2) (b:=(-3)) (c:=0) (μ:=2) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_singleton]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 2 (-3) 0 2 (-1) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ ((-1):ℝ); norm_num

theorem row3 : Clean (2,-4,-2,7) (1,1,3,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{point 2 (-4) 2},{(1,0),point 2 (-4) 1},∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 2 (-4) (-2) 7 u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = 2 ∨ r = 1 :=
            two_other (a:=2) (b:=(-4)) (c:=(-2)) (μ:=7) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 2 (-4) (-2) 7 (-2) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ ((-2):ℝ); norm_num

theorem row4 : Clean (-1,2,0,-1) (1,2,1,1) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{(1,0),point (-1) 2 0},∅,{point (-1) 2 (-1/2)},?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve (-1) 2 0 (-1) u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = (-1/2) ∨ r = 0 :=
            two_other (a:=(-1)) (b:=2) (c:=0) (μ:=(-1)) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate (-1) 2 0 (-1) 2 (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ (2:ℝ); norm_num

theorem row5 : Clean (2,-3,0,1) (1,2,2,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{point 2 (-3) 0,point 2 (-3) (-2)},{(1,0)},∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 2 (-3) 0 1 u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = 0 ∨ r = (-2) :=
            two_other (a:=2) (b:=(-3)) (c:=0) (μ:=1) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 2 (-3) 0 1 (-1) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ ((-1):ℝ); norm_num

theorem row6 : Clean (8,-2,-2,5) (3,0,2,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨∅,{(1,0)},∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 8 (-2) (-2) 5 u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · exact (no_other (a:=8) (b:=(-2)) (c:=(-2)) (μ:=5) (by norm_num) hr).elim
      all_goals simp only [forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 8 (-2) (-2) 5 (-2) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ ((-2):ℝ); norm_num

theorem row7 : Clean (-2,0,1,-2) (3,1,1,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{(1,0)},∅,∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve (-2) 0 1 (-2) u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · exact (no_other (a:=(-2)) (b:=0) (c:=1) (μ:=(-2)) (by norm_num) hr).elim
      all_goals simp only [forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate (-2) 0 1 (-2) (-5) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    left; norm_num [fieldAt,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient,secant]

theorem row8 : Clean (6,5,4,-6) (3,1,2,1) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{point 6 5 (-1)},{point 6 5 (4/5)},{(1,0)},?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 6 5 4 (-6) u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = (4/5) ∨ r = (-1) :=
            two_other (a:=6) (b:=5) (c:=4) (μ:=(-6)) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_singleton]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 6 5 4 (-6) (-1) (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ ((-1):ℝ); norm_num

theorem row9 : Clean (0,-2,-4,-1) (3,2,1,1) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{(1,0),point 0 (-2) (-1)},∅,{point 0 (-2) 4},?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve 0 (-2) (-4) (-1) u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = (-1) ∨ r = 4 :=
            two_other (a:=0) (b:=(-2)) (c:=(-4)) (μ:=(-1)) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate 0 (-2) (-4) (-1) 6 (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ (6:ℝ); norm_num

theorem row10 : Clean (-2,8,0,3) (3,2,2,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{(1,0),point (-2) 8 0},{point (-2) 8 (-11/3)},∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve (-2) 8 0 3 u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = (-11/3) ∨ r = 0 :=
            two_other (a:=(-2)) (b:=8) (c:=0) (μ:=3) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate (-2) 8 0 3 1 (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ (1:ℝ); norm_num

theorem row11 : Clean (-1,-1,-4,-1) (3,3,1,0) := by
  refine ⟨?_,?_,by norm_num [first],?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,fieldAt,secant,Binary.resultant]))
    · norm_num [delta,fieldAt,secant,Binary.delta]
  · refine ⟨{(1,0),point (-1) (-1) (-1),point (-1) (-1) 2},∅,∅,?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases solve (-1) (-1) (-4) (-1) u hu with rfl|rfl|⟨r,hr,_,rfl⟩
        · exact .inl rfl
        · simp
        · have he : r = (-1) ∨ r = 2 :=
            two_other (a:=(-1)) (b:=(-1)) (c:=(-4)) (μ:=(-1)) (by norm_num) (by norm_num) (by norm_num) hr
          rcases he with rfl|rfl <;> simp
      all_goals simp only [forall_mem_insert,forall_mem_singleton,mem_empty_iff_false,false_implies,implies_true]
      all_goals norm_num [fieldAt,motion,determinant,trace,point,Prod.ext_iff]
    · norm_num [fieldAt,angularTag,Binary.angularClass,Binary.delta,secant,point,ncard_insert_of_notMem,Prod.ext_iff]
  · refine ⟨certificate (-1) (-1) (-4) (-1) 6 (by norm_num) (by norm_num [A]) (by norm_num [A,B,D]),?_⟩
    right; change -3 ≤ (6:ℝ); norm_num

end Chambers.Double.Witness

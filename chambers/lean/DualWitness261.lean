import DualTest261

/-! Nine rational simultaneous-birth tests. The fourth and ninth
have the same profile and require a finer separating invariant. -/
open Set
noncomputable section
namespace Chambers.Dual
open Double (point secant motion determinant trace no_other two_other)

theorem row1 : Test 2 (-1) (-2) (1,0,1,1) := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,F,secant,Binary.resultant]))
    · norm_num [delta,F,secant,Binary.delta]
  · right; left; norm_num [beta]
  refine ⟨∅,∅,∅,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases Double.solve 2 (-1) (-2) 0 x hx with rfl|rfl|⟨r,hr,_,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact (no_other (a:=2) (b:=(-1)) (c:=(-2)) (μ:=0) (by norm_num) hr).elim
  · exact empty_subset _
  · exact empty_subset _
  · exact empty_subset _
  · norm_num [angularTag,F,secant,Binary.angularClass,Binary.delta,point,ncard_insert_of_notMem,Prod.ext_iff]

theorem row2 : Test 4 (-7) (-4) (1,1,1,2) := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,F,secant,Binary.resultant]))
    · norm_num [delta,F,secant,Binary.delta]
  · right; left; norm_num [beta]
  refine ⟨{point 4 (-7) (-1)},∅,{point 4 (-7) (-4/3)},?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases Double.solve 4 (-7) (-4) 0 x hx with rfl|rfl|⟨r,hr,_,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    have he : r=(-1) ∨ r=(-4/3) :=
      two_other (a:=4) (b:=(-7)) (c:=(-4)) (μ:=0) (by norm_num) (by norm_num) (by norm_num) hr
    rcases he with rfl|rfl <;> simp
  · norm_num [singleton_subset_iff,Zeros.saddles,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · exact empty_subset _
  · norm_num [singleton_subset_iff,Zeros.sinks,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · norm_num [angularTag,F,secant,Binary.angularClass,Binary.delta,point,ncard_insert_of_notMem,Prod.ext_iff]

theorem row3 : Test (3/2) (-7/4) (-3/2) (1,1,2,1) := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,F,secant,Binary.resultant]))
    · norm_num [delta,F,secant,Binary.delta]
  · right; left; norm_num [beta]
  refine ⟨{point (3/2) (-7/4) (-2)},{point (3/2) (-7/4) (-3/2)},∅,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases Double.solve (3/2) (-7/4) (-3/2) 0 x hx with rfl|rfl|⟨r,hr,_,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    have he : r=(-2) ∨ r=(-3/2) :=
      two_other (a:=(3/2)) (b:=(-7/4)) (c:=(-3/2)) (μ:=0) (by norm_num) (by norm_num) (by norm_num) hr
    rcases he with rfl|rfl <;> simp
  · norm_num [singleton_subset_iff,Zeros.saddles,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · norm_num [singleton_subset_iff,Zeros.sources,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · exact empty_subset _
  · norm_num [angularTag,F,secant,Binary.angularClass,Binary.delta,point,ncard_insert_of_notMem,Prod.ext_iff]

theorem row4 : Test 4 (-13) (-4) (1,2,1,1) := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,F,secant,Binary.resultant]))
    · norm_num [delta,F,secant,Binary.delta]
  · right; left; norm_num [beta]
  refine ⟨{point 4 (-13) (-4),point 4 (-13) (-1/3)},∅,∅,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases Double.solve 4 (-13) (-4) 0 x hx with rfl|rfl|⟨r,hr,_,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    have he : r=(-4) ∨ r=(-1/3) :=
      two_other (a:=4) (b:=(-13)) (c:=(-4)) (μ:=0) (by norm_num) (by norm_num) (by norm_num) hr
    rcases he with rfl|rfl <;> simp
  · norm_num [insert_subset_iff,singleton_subset_iff,Zeros.saddles,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · exact empty_subset _
  · exact empty_subset _
  · norm_num [angularTag,F,secant,Binary.angularClass,Binary.delta,point,ncard_insert_of_notMem,Prod.ext_iff]

theorem row5 : Test 2 (-1/4) (-3) (3,0,1,1) := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,F,secant,Binary.resultant]))
    · norm_num [delta,F,secant,Binary.delta]
  · right; right; norm_num
  refine ⟨∅,∅,∅,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases Double.solve 2 (-1/4) (-3) 0 x hx with rfl|rfl|⟨r,hr,_,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact (no_other (a:=2) (b:=(-1/4)) (c:=(-3)) (μ:=0) (by norm_num) hr).elim
  · exact empty_subset _
  · exact empty_subset _
  · exact empty_subset _
  · norm_num [angularTag,F,secant,Binary.angularClass,Binary.delta,point,ncard_insert_of_notMem,Prod.ext_iff]

theorem row6 : Test 352 (-864) (-528) (3,1,1,2) := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,F,secant,Binary.resultant]))
    · norm_num [delta,F,secant,Binary.delta]
  · right; right; norm_num
  refine ⟨{point 352 (-864) (-44/39)},∅,{point 352 (-864) (-4/3)},?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases Double.solve 352 (-864) (-528) 0 x hx with rfl|rfl|⟨r,hr,_,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    have he : r=(-4/3) ∨ r=(-44/39) :=
      two_other (a:=352) (b:=(-864)) (c:=(-528)) (μ:=0) (by norm_num) (by norm_num) (by norm_num) hr
    rcases he with rfl|rfl <;> simp
  · norm_num [singleton_subset_iff,Zeros.saddles,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · exact empty_subset _
  · norm_num [singleton_subset_iff,Zeros.sinks,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · norm_num [angularTag,F,secant,Binary.angularClass,Binary.delta,point,ncard_insert_of_notMem,Prod.ext_iff]

theorem row7 : Test (432/431) (-54/431) (-648/431) (3,1,2,1) := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,F,secant,Binary.resultant]))
    · norm_num [delta,F,secant,Binary.delta]
  · right; right; norm_num
  refine ⟨{point (432/431) (-54/431) (-36)},{point (432/431) (-54/431) (-18)},∅,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases Double.solve (432/431) (-54/431) (-648/431) 0 x hx with rfl|rfl|⟨r,hr,_,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    have he : r=(-18) ∨ r=(-36) :=
      two_other (a:=(432/431)) (b:=(-54/431)) (c:=(-648/431)) (μ:=0) (by norm_num) (by norm_num) (by norm_num) hr
    rcases he with rfl|rfl <;> simp
  · norm_num [singleton_subset_iff,Zeros.saddles,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · norm_num [singleton_subset_iff,Zeros.sources,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · exact empty_subset _
  · norm_num [angularTag,F,secant,Binary.angularClass,Binary.delta,point,ncard_insert_of_notMem,Prod.ext_iff]

theorem row8 : Test 4 (-31) (-36) (3,2,1,1) := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,F,secant,Binary.resultant]))
    · norm_num [delta,F,secant,Binary.delta]
  · left; norm_num [leadingTag,F,secant,Binary.resultant,Binary.leadingClass,Binary.orient]
  refine ⟨{point 4 (-31) (-9),point 4 (-31) (-4/3)},∅,∅,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases Double.solve 4 (-31) (-36) 0 x hx with rfl|rfl|⟨r,hr,_,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    have he : r=(-9) ∨ r=(-4/3) :=
      two_other (a:=4) (b:=(-31)) (c:=(-36)) (μ:=0) (by norm_num) (by norm_num) (by norm_num) hr
    rcases he with rfl|rfl <;> simp
  · norm_num [insert_subset_iff,singleton_subset_iff,Zeros.saddles,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · exact empty_subset _
  · exact empty_subset _
  · norm_num [angularTag,F,secant,Binary.angularClass,Binary.delta,point,ncard_insert_of_notMem,Prod.ext_iff]

theorem row9 : Test 4 8 3 (1,2,1,1) := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,F,secant,Binary.resultant]))
    · norm_num [delta,F,secant,Binary.delta]
  · right; left; norm_num [beta]
  refine ⟨{point 4 8 3,point 4 8 (-1/3)},∅,∅,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases Double.solve 4 8 3 0 x hx with rfl|rfl|⟨r,hr,_,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    have he : r=3 ∨ r=(-1/3) :=
      two_other (a:=4) (b:=8) (c:=3) (μ:=0) (by norm_num) (by norm_num) (by norm_num) hr
    rcases he with rfl|rfl <;> simp
  · norm_num [insert_subset_iff,singleton_subset_iff,Zeros.saddles,zeros,F,motion,determinant,trace,point,Prod.ext_iff]
  · exact empty_subset _
  · exact empty_subset _
  · norm_num [angularTag,F,secant,Binary.angularClass,Binary.delta,point,ncard_insert_of_notMem,Prod.ext_iff]

end Chambers.Dual

import ExtremeTest261

/-! Weak extreme marks with rational coordinates. The quartic
roots, projective multiplier, first focal value, and type of
each remaining equilibrium are verified by polynomial identities. -/
open Set
noncomputable section
namespace Chambers.Extreme.Witness
open FourCycles.Focus.General (mode poly wave back frame original K)
open FourCycles.Confinement (freq)

def p0 : Params := ⟨15,-20,10,10,33⟩

set_option maxHeartbeats 1800000 in
theorem row0 : Test p0 1 (-20/64) (3,0,2,0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [det,form,p0,point]
  · norm_num [vel,hom,form,p0,point,Prod.ext_iff]
  · norm_num [tr,form,p0,point]
  · norm_num [Affine.jac,form,p0,point]
  · have he : freq (field (form p0)) (point 1) = 8 := by
      rw [freq,field_det]
      norm_num [det,form,p0,point]
    rw [Hopf.first,FourCycles.Focus.General.D4_formula]
    simp only [mode,poly,wave,back,frame,FourCycles.Focus.General.R,K,he]
    norm_num [original,field,FourCycles.Poly.dx,point,form,p0]
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,form,p0,Binary.resultant]))
    · norm_num [delta,form,p0,Binary.delta]
  · apply bound (by norm_num) (u:=40/64) (v:=280/64) (a:=880/64) (b:=960/64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro x; unfold T R p0; dsimp only; ring
  · refine ⟨∅,{point (-1)},∅,?_,?_,?_,?_,?_⟩
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := solve hu
      have he : 2 * (x-1) * (x-(-1)) * (x^2+5*x+10) = 0 := by
        unfold R p0 at hx; dsimp only at hx; linear_combination hx
      have hn : x^2+5*x+10 ≠ 0 := by nlinarith [sq_nonneg (2*x+5)]
      simp only [mul_eq_zero,sub_eq_zero,OfNat.ofNat_ne_zero,false_or,hn,or_false] at he
      rcases he with rfl|rfl <;> simp
    all_goals try simp only [forall_mem_singleton]
    all_goals norm_num [angularTag,Binary.angularClass,Binary.delta,form,p0,point,
      ncard_insert_of_notMem,Prod.ext_iff,vel,hom,det,tr]

def p1 : Params := ⟨51,-46,46,2,51⟩

set_option maxHeartbeats 1800000 in
theorem row1 : Test p1 1 (-56/144) (3,0,1,1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [det,form,p1,point]
  · norm_num [vel,hom,form,p1,point,Prod.ext_iff]
  · norm_num [tr,form,p1,point]
  · norm_num [Affine.jac,form,p1,point]
  · have he : freq (field (form p1)) (point 1) = 12 := by
      rw [freq,field_det]
      norm_num [det,form,p1,point]
    rw [Hopf.first,FourCycles.Focus.General.D4_formula]
    simp only [mode,poly,wave,back,frame,FourCycles.Focus.General.R,K,he]
    norm_num [original,field,FourCycles.Poly.dx,point,form,p1]
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,form,p1,Binary.resultant]))
    · norm_num [delta,form,p1,Binary.delta]
  · apply bound (by norm_num) (u:=112/144) (v:=2800/144) (a:=5488/144) (b:=7344/144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro x; unfold T R p1; dsimp only; ring
  · refine ⟨∅,∅,{point (-23)},?_,?_,?_,?_,?_⟩
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := solve hu
      have he : 2 * (x-1) * (x-(-23)) * (x^2+1*x+1) = 0 := by
        unfold R p1 at hx; dsimp only at hx; linear_combination hx
      have hn : x^2+1*x+1 ≠ 0 := by nlinarith [sq_nonneg (2*x+1)]
      simp only [mul_eq_zero,sub_eq_zero,OfNat.ofNat_ne_zero,false_or,hn,or_false] at he
      rcases he with rfl|rfl <;> simp
    all_goals try simp only [forall_mem_singleton]
    all_goals norm_num [angularTag,Binary.angularClass,Binary.delta,form,p1,point,
      ncard_insert_of_notMem,Prod.ext_iff,vel,hom,det,tr]

def p2 : Params := ⟨61,-104,56,56,163⟩

set_option maxHeartbeats 1800000 in
theorem row2 : Test p2 1 (-66/324) (3,1,2,1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [det,form,p2,point]
  · norm_num [vel,hom,form,p2,point,Prod.ext_iff]
  · norm_num [tr,form,p2,point]
  · norm_num [Affine.jac,form,p2,point]
  · have he : freq (field (form p2)) (point 1) = 18 := by
      rw [freq,field_det]
      norm_num [det,form,p2,point]
    rw [Hopf.first,FourCycles.Focus.General.D4_formula]
    simp only [mode,poly,wave,back,frame,FourCycles.Focus.General.R,K,he]
    norm_num [original,field,FourCycles.Poly.dx,point,form,p2]
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,form,p2,Binary.resultant]))
    · norm_num [delta,form,p2,Binary.delta]
  · apply bound (by norm_num) (u:=132/324) (v:=3960/324) (a:=14520/324) (b:=19764/324) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro x; unfold T R p2; dsimp only; ring
  · refine ⟨{point (-2)},{point (-1)},{point (-26)},?_,?_,?_,?_,?_⟩
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := solve hu
      have he : 2 * (x-1) * (x-(-2)) * (x-(-1)) * (x-(-26)) = 0 := by
        unfold R p2 at hx; dsimp only at hx; linear_combination hx
      simp only [mul_eq_zero,sub_eq_zero,OfNat.ofNat_ne_zero,false_or] at he
      rcases he with ((rfl|rfl)|rfl)|rfl <;> simp
    all_goals try simp only [forall_mem_singleton]
    all_goals norm_num [angularTag,Binary.angularClass,Binary.delta,form,p2,point,
      ncard_insert_of_notMem,Prod.ext_iff,vel,hom,det,tr]

def p3 : Params := ⟨144,-240,16,268,130⟩

set_option maxHeartbeats 1800000 in
theorem row3 : Test p3 4 (-56/3600) (3,1,3,0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [det,form,p3,point]
  · norm_num [vel,hom,form,p3,point,Prod.ext_iff]
  · norm_num [tr,form,p3,point]
  · norm_num [Affine.jac,form,p3,point]
  · have he : freq (field (form p3)) (point 4) = 15 := by
      rw [freq,field_det]
      norm_num [det,form,p3,point]
    rw [Hopf.first,FourCycles.Focus.General.D4_formula]
    simp only [mode,poly,wave,back,frame,FourCycles.Focus.General.R,K,he]
    norm_num [original,field,FourCycles.Poly.dx,point,form,p3]
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,form,p3,Binary.resultant]))
    · norm_num [delta,form,p3,Binary.delta]
  · apply bound (by norm_num) (u:=112/3600) (v:=1792/3600) (a:=11760/3600) (b:=32400/3600) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro x; unfold T R p3; dsimp only; ring
  · refine ⟨{point (-5)},{point (-1),point (-6)},∅,?_,?_,?_,?_,?_⟩
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := solve hu
      have he : 2 * (x-4) * (x-(-5)) * (x-(-1)) * (x-(-6)) = 0 := by
        unfold R p3 at hx; dsimp only at hx; linear_combination hx
      simp only [mul_eq_zero,sub_eq_zero,OfNat.ofNat_ne_zero,false_or] at he
      rcases he with ((rfl|rfl)|rfl)|rfl <;> simp
    all_goals try simp only [forall_mem_insert,forall_mem_singleton]
    all_goals norm_num [angularTag,Binary.angularClass,Binary.delta,form,p3,point,
      ncard_insert_of_notMem,Prod.ext_iff,vel,hom,det,tr]

def p4 : Params := ⟨153,-288,36,-516,-113⟩

set_option maxHeartbeats 1800000 in
theorem row4 : Test p4 3 (-66/324) (3,1,1,2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [det,form,p4,point]
  · norm_num [vel,hom,form,p4,point,Prod.ext_iff]
  · norm_num [tr,form,p4,point]
  · norm_num [Affine.jac,form,p4,point]
  · have he : freq (field (form p4)) (point 3) = 6 := by
      rw [freq,field_det]
      norm_num [det,form,p4,point]
    rw [Hopf.first,FourCycles.Focus.General.D4_formula]
    simp only [mode,poly,wave,back,frame,FourCycles.Focus.General.R,K,he]
    norm_num [original,field,FourCycles.Poly.dx,point,form,p4]
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,form,p4,Binary.resultant]))
    · norm_num [delta,form,p4,Binary.delta]
  · apply bound (by norm_num) (u:=132/324) (v:=3168/324) (a:=264/324) (b:=5508/324) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro x; unfold T R p4; dsimp only; ring
  · refine ⟨{point 2},∅,{point 1,point (-24)},?_,?_,?_,?_,?_⟩
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := solve hu
      have he : 2 * (x-3) * (x-2) * (x-1) * (x-(-24)) = 0 := by
        unfold R p4 at hx; dsimp only at hx; linear_combination hx
      simp only [mul_eq_zero,sub_eq_zero,OfNat.ofNat_ne_zero,false_or] at he
      rcases he with ((rfl|rfl)|rfl)|rfl <;> simp
    all_goals try simp only [forall_mem_insert,forall_mem_singleton]
    all_goals norm_num [angularTag,Binary.angularClass,Binary.delta,form,p4,point,
      ncard_insert_of_notMem,Prod.ext_iff,vel,hom,det,tr]

def p5 : Params := ⟨308,-1960,-48,168,610⟩

set_option maxHeartbeats 1800000 in
theorem row5 : Test p5 14 (-92/28224) (3,1,2,1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [det,form,p5,point]
  · norm_num [vel,hom,form,p5,point,Prod.ext_iff]
  · norm_num [tr,form,p5,point]
  · norm_num [Affine.jac,form,p5,point]
  · have he : freq (field (form p5)) (point 14) = 12 := by
      rw [freq,field_det]
      norm_num [det,form,p5,point]
    rw [Hopf.first,FourCycles.Focus.General.D4_formula]
    simp only [mode,poly,wave,back,frame,FourCycles.Focus.General.R,K,he]
    norm_num [original,field,FourCycles.Poly.dx,point,form,p5]
  · apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,form,p5,Binary.resultant]))
    · norm_num [delta,form,p5,Binary.delta]
  · apply bound (by norm_num) (u:=184/28224) (v:=736/28224) (a:=12328/28224) (b:=44352/28224) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro x; unfold T R p5; dsimp only; ring
  · refine ⟨{point 7},{point (-2)},{point 5},?_,?_,?_,?_,?_⟩
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := solve hu
      have he : 2 * (x-14) * (x-7) * (x-5) * (x-(-2)) = 0 := by
        unfold R p5 at hx; dsimp only at hx; linear_combination hx
      simp only [mul_eq_zero,sub_eq_zero,OfNat.ofNat_ne_zero,false_or] at he
      rcases he with ((rfl|rfl)|rfl)|rfl <;> simp
    all_goals try simp only [forall_mem_singleton]
    all_goals norm_num [angularTag,Binary.angularClass,Binary.delta,form,p5,point,
      ncard_insert_of_notMem,Prod.ext_iff,vel,hom,det,tr]

end Chambers.Extreme.Witness

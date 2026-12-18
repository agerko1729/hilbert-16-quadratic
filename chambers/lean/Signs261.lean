import Problem261
import Infinity261

/-! Polynomial tests for equilibrium degeneracy at infinity.
Angular and leading labels are invariant on the connected components
of the actual cycle-discriminant complement. -/
noncomputable section
namespace Chambers

def delta (f : Coeff) : ℝ := Binary.delta (f 9) (f 10-f 3) (f 11-f 4) (-f 5)

def leadResultant (f : Coeff) : ℝ := Binary.resultant (f 3) (f 4) (f 5) (f 9) (f 10) (f 11)

def leadingTag (f : Coeff) : ℤ := Binary.leadingClass (f 3) (f 4) (f 5) (f 9) (f 10) (f 11)

def angularTag (f : Coeff) : ℕ := Binary.angularClass (f 9) (f 10-f 3) (f 11-f 4) (-f 5)

theorem ang_cubic (f : Coeff) (x y : ℝ) :
    ang f (x,y) = Binary.cubic (f 9) (f 10-f 3) (f 11-f 4) (-f 5) x y := by
  simp only [ang,hom,Binary.cubic]
  ring

theorem turn_cubic (f : Coeff) (x y : ℝ) :
    turn f (x,y) = Binary.turn (f 9) (f 10-f 3) (f 11-f 4) (-f 5) x y := by
  simp only [turn,Binary.turn,Binary.quad]
  ring

theorem paired_quad (f : Coeff) (x y : ℝ) :
    hom f (x,y) 0 =
      (Binary.quad (f 3) (f 4) (f 5) x y,Binary.quad (f 9) (f 10) (f 11) x y) := by
  simp [hom,Binary.quad]

private theorem nz (x y : ℝ) : ((x,y) : Plane) ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  change ¬ (x,y) = (0,0) ↔ _
  rw [Prod.mk.injEq]
  exact not_and_or

theorem delta_criterion (f : Coeff) :
    delta f = 0 ↔ ∃ p : Plane, p ≠ 0 ∧ ang f p = 0 ∧ turn f p = 0 := by
  rw [delta,Binary.delta_eq_zero_iff]
  constructor
  · rintro ⟨x,y,h,g,t⟩
    exact ⟨(x,y),(nz x y).mpr h,(ang_cubic f x y).trans g,(turn_cubic f x y).trans t⟩
  · rintro ⟨⟨x,y⟩,h,g,t⟩
    exact ⟨x,y,(nz x y).mp h,(ang_cubic f x y).symm.trans g,(turn_cubic f x y).symm.trans t⟩

theorem leading_criterion (f : Coeff) :
    LeadingRegular f ↔ ¬ Binary.Common (f 3) (f 4) (f 5) (f 9) (f 10) (f 11) := by
  constructor
  · rintro h ⟨x,y,hn,hp,hq⟩
    exact h (x,y) ((nz x y).mpr hn) (by rw [paired_quad,hp,hq]; rfl)
  · rintro h ⟨x,y⟩ hn hh
    rw [paired_quad] at hh
    exact h ⟨x,y,(nz x y).mp hn,congrArg Prod.fst hh,congrArg Prod.snd hh⟩

theorem leading_polynomial (f : Coeff) :
    LeadingRegular f ↔ leadResultant f ≠ 0 ∨ (f 4)^2 < 4*f 3*f 5 ∨ (f 10)^2 < 4*f 9*f 11 :=
  (leading_criterion f).trans Binary.no_common_iff

theorem infinity_regular {f : Coeff} (h : LeadingRegular f) (hd : delta f ≠ 0) :
    ¬ badInfinity f := by
  rintro ⟨p,hp,ha,hp'|ht⟩
  · exact h p hp hp'
  · exact hd ((delta_criterion f).mpr ⟨p,hp,ha,ht⟩)

theorem infinity_regular_iff (f : Coeff) :
    ¬ badInfinity f ↔ LeadingRegular f ∧ delta f ≠ 0 := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => infinity_regular h.1 h.2⟩
  · intro p hp hh
    exact h ⟨p,hp,by simp [ang,hh],.inl hh⟩
  · intro he
    obtain ⟨p,hp,ha,ht⟩ := (delta_criterion f).mp he
    exact h ⟨p,hp,ha,.inr ht⟩

theorem delta_ne_zero {f : Coeff} (hf : f ∈ U) : delta f ≠ 0 :=
  ((infinity_regular_iff f).mp fun h => no_event hf (.inr (.inl h))).2

theorem continuous_delta : Continuous delta := by
  unfold delta Binary.delta
  fun_prop

theorem continuous_leadResultant : Continuous leadResultant := by
  unfold leadResultant Binary.resultant
  fun_prop

theorem open_leading_poly : IsOpen {f : Coeff | LeadingRegular f} := by
  simp only [leading_polynomial]
  have h (i j k : Fin 12) : IsOpen {f : Coeff | (f j)^2 < 4*f i*f k} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact (isOpen_ne_fun continuous_leadResultant continuous_const).union
    ((h 3 4 5).union (h 9 10 11))

theorem open_infinity : IsOpen {f : Coeff | ¬ badInfinity f} := by
  simp only [infinity_regular_iff]
  exact open_leading_poly.inter (isOpen_ne_fun continuous_delta continuous_const)

private theorem coord (i : Fin 12) : Continuous (fun f : ↥U => f.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem angularTag_locallyConstant : IsLocallyConstant (fun f : ↥U => angularTag f) := by
  unfold angularTag
  exact Binary.angularClass_locallyConstant (coord 9) ((coord 10).sub (coord 3))
    ((coord 11).sub (coord 4)) (coord 5).neg (fun z => delta_ne_zero z.property)

theorem leadingTag_locallyConstant : IsLocallyConstant (fun f : ↥U => leadingTag f) := by
  unfold leadingTag
  exact Binary.leadingClass_locallyConstant (coord 3) (coord 4)
    (coord 5) (coord 9) (coord 10) (coord 11)
    (fun z => (leading_criterion _).mp (regular_of_mem z.property))

theorem tags_eq {a b : ↥U} (h : ConnectedComponents.mk a = ConnectedComponents.mk b) :
    angularTag a = angularTag b ∧ leadingTag a = leadingTag b := by
  have hm : a ∈ connectedComponent b := ConnectedComponents.coe_eq_coe'.mp h
  exact ⟨angularTag_locallyConstant.apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hm mem_connectedComponent,
    leadingTag_locallyConstant.apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hm mem_connectedComponent⟩

theorem separated (a b : ↥U) (h₁ : delta a < 0) (h₂ : 0 < delta b) :
    ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
  intro he
  have h := (tags_eq he).1
  change (if 0 < delta a then (3:ℕ) else 1) = (if 0 < delta b then 3 else 1) at h
  simp [h₁.not_gt,h₂] at h

end Chambers

import Spec261

/-! Exact rational equilibrium certificates. The suffix gives the number of
positive index equilibria, finite saddles, directions and sources, in order. -/
noncomputable section
namespace Chambers.Potential

theorem spec0010 : Spec (axial (-1) (-1) (-2) 0)
    ∅ ∅ ∅ := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      nlinarith only [ha, sq_nonneg (2*(-1)*x+0)]
    · have ht : x = 0 := by linarith only [hx]
      subst x
      nlinarith only [ha, sq_nonneg y]
  · simp
  · simp
  · simp

theorem sample0010 : ¬ badFinite (axial (-1) (-1) (-2) 0) ∧ ¬ badInfinity (axial (-1) (-1) (-2) 0) ∧
    profile (axial (-1) (-1) (-2) 0) = (1,0,0,0) := by
  refine ⟨spec0010.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec0010.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec0030 : Spec (axial (-1) (-2) (-1) 0)
    ∅ ∅ ∅ := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      nlinarith only [ha, sq_nonneg (2*(-1)*x+0)]
    · have ht : x = 0 := by linarith only [hx]
      subst x
      nlinarith only [ha, sq_nonneg y]
  · simp
  · simp
  · simp

theorem sample0030 : ¬ badFinite (axial (-1) (-2) (-1) 0) ∧ ¬ badInfinity (axial (-1) (-2) (-1) 0) ∧
    profile (axial (-1) (-2) (-1) 0) = (3,0,0,0) := by
  refine ⟨spec0030.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec0030.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec0230 : Spec (axial (-1) 1 (-1) 0)
    {(0,1), (0,(-1))} ∅ ∅ := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      nlinarith only [ha, sq_nonneg (2*(-1)*x+0)]
    · have ht : x = 0 := by linarith only [hx]
      subst x
      have hh : (y - 1)*(y - (-1)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : y = 1 := sub_eq_zero.mp hb
        subst y
        simp
      · have : y = (-1) := sub_eq_zero.mp hb
        subst y
        simp
  · norm_num [axial_zero,axial_det,axial_tr]
  · simp
  · simp

theorem sample0230 : ¬ badFinite (axial (-1) 1 (-1) 0) ∧ ¬ badInfinity (axial (-1) 1 (-1) 0) ∧
    profile (axial (-1) 1 (-1) 0) = (3,2,0,0) := by
  refine ⟨spec0230.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec0230.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec1110 : Spec (axial (-3) (-1) 0 (-1))
    {((-1/3),0)} ∅ {(0,0)} := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - 0)*(x - (-1/3)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = 0 := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = (-1/3) := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (-1/2) := by linarith only [hx]
      subst x
      nlinarith only [ha, sq_nonneg y]
  · norm_num [axial_zero,axial_det,axial_tr]
  · simp
  · norm_num [axial_zero,axial_det,axial_tr]

theorem sample1110 : ¬ badFinite (axial (-3) (-1) 0 (-1)) ∧ ¬ badInfinity (axial (-3) (-1) 0 (-1)) ∧
    profile (axial (-3) (-1) 0 (-1)) = (1,1,0,1) := by
  refine ⟨spec1110.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec1110.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec1111 : Spec (axial (-3) (-1) 0 1)
    {((1/3),0)} {(0,0)} ∅ := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - (1/3))*(x - 0) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = (1/3) := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = 0 := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (1/2) := by linarith only [hx]
      subst x
      nlinarith only [ha, sq_nonneg y]
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]
  · simp

theorem sample1111 : ¬ badFinite (axial (-3) (-1) 0 1) ∧ ¬ badInfinity (axial (-3) (-1) 0 1) ∧
    profile (axial (-3) (-1) 0 1) = (1,1,1,0) := by
  refine ⟨spec1111.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec1111.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec1130 : Spec (axial (-1) (-4) (-2) 3)
    {(1,0)} ∅ {(2,0)} := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - 2)*(x - 1) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = 2 := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = 1 := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (3/4) := by linarith only [hx]
      subst x
      nlinarith only [ha, sq_nonneg y]
  · norm_num [axial_zero,axial_det,axial_tr]
  · simp
  · norm_num [axial_zero,axial_det,axial_tr]

theorem sample1130 : ¬ badFinite (axial (-1) (-4) (-2) 3) ∧ ¬ badInfinity (axial (-1) (-4) (-2) 3) ∧
    profile (axial (-1) (-4) (-2) 3) = (3,1,0,1) := by
  refine ⟨spec1130.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec1130.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec1131 : Spec (axial (-1) (-4) (-2) (-3))
    {((-1),0)} {((-2),0)} ∅ := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - (-1))*(x - (-2)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = (-1) := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = (-2) := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (-3/4) := by linarith only [hx]
      subst x
      nlinarith only [ha, sq_nonneg y]
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]
  · simp

theorem sample1131 : ¬ badFinite (axial (-1) (-4) (-2) (-3)) ∧ ¬ badInfinity (axial (-1) (-4) (-2) (-3)) ∧
    profile (axial (-1) (-4) (-2) (-3)) = (3,1,1,0) := by
  refine ⟨spec1131.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec1131.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec1330 : Spec (axial (-2) 1 0 (-1))
    {((-1/2),0), ((1/2),1), ((1/2),(-1))} ∅ {(0,0)} := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - 0)*(x - (-1/2)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = 0 := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = (-1/2) := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (1/2) := by linarith only [hx]
      subst x
      have hh : (y - 1)*(y - (-1)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : y = 1 := sub_eq_zero.mp hb
        subst y
        simp
      · have : y = (-1) := sub_eq_zero.mp hb
        subst y
        simp
  · norm_num [axial_zero,axial_det,axial_tr]
  · simp
  · norm_num [axial_zero,axial_det,axial_tr]

theorem sample1330 : ¬ badFinite (axial (-2) 1 0 (-1)) ∧ ¬ badInfinity (axial (-2) 1 0 (-1)) ∧
    profile (axial (-2) 1 0 (-1)) = (3,3,0,1) := by
  refine ⟨spec1330.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec1330.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec1331 : Spec (axial (-2) 1 0 1)
    {((1/2),0), ((-1/2),1), ((-1/2),(-1))} {(0,0)} ∅ := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - (1/2))*(x - 0) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = (1/2) := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = 0 := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (-1/2) := by linarith only [hx]
      subst x
      have hh : (y - 1)*(y - (-1)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : y = 1 := sub_eq_zero.mp hb
        subst y
        simp
      · have : y = (-1) := sub_eq_zero.mp hb
        subst y
        simp
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]
  · simp

theorem sample1331 : ¬ badFinite (axial (-2) 1 0 1) ∧ ¬ badInfinity (axial (-2) 1 0 1) ∧
    profile (axial (-2) 1 0 1) = (3,3,1,0) := by
  refine ⟨spec1331.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec1331.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec2011 : Spec (axial (-1) 1 2 (-1))
    ∅ {((-2),0)} {(1,0)} := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - 1)*(x - (-2)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = 1 := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = (-2) := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (-1/2) := by linarith only [hx]
      subst x
      nlinarith only [ha, sq_nonneg y]
  · simp
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]

theorem sample2011 : ¬ badFinite (axial (-1) 1 2 (-1)) ∧ ¬ badInfinity (axial (-1) 1 2 (-1)) ∧
    profile (axial (-1) 1 2 (-1)) = (1,0,1,1) := by
  refine ⟨spec2011.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec2011.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec2031 : Spec (axial (-3) 1 2 (-1))
    ∅ {((-1),0)} {((2/3),0)} := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - (2/3))*(x - (-1)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = (2/3) := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = (-1) := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (-1/2) := by linarith only [hx]
      subst x
      nlinarith only [ha, sq_nonneg y]
  · simp
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]

theorem sample2031 : ¬ badFinite (axial (-3) 1 2 (-1)) ∧ ¬ badInfinity (axial (-3) 1 2 (-1)) ∧
    profile (axial (-3) 1 2 (-1)) = (3,0,1,1) := by
  refine ⟨spec2031.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec2031.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec2211 : Spec (axial (-9) (-1) 1 0)
    {(0,(-1)), (0,1)} {((-1/3),0)} {((1/3),0)} := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - (1/3))*(x - (-1/3)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = (1/3) := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = (-1/3) := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = 0 := by linarith only [hx]
      subst x
      have hh : (y - (-1))*(y - 1) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : y = (-1) := sub_eq_zero.mp hb
        subst y
        simp
      · have : y = 1 := sub_eq_zero.mp hb
        subst y
        simp
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]

theorem sample2211 : ¬ badFinite (axial (-9) (-1) 1 0) ∧ ¬ badInfinity (axial (-9) (-1) 1 0) ∧
    profile (axial (-9) (-1) 1 0) = (1,2,1,1) := by
  refine ⟨spec2211.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec2211.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec2231 : Spec (axial (-1) (-1) 0 (-1))
    {((-1/2),(-1/2)), ((-1/2),(1/2))} {((-1),0)} {(0,0)} := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - 0)*(x - (-1)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = 0 := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = (-1) := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (-1/2) := by linarith only [hx]
      subst x
      have hh : (y - (-1/2))*(y - (1/2)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : y = (-1/2) := sub_eq_zero.mp hb
        subst y
        simp
      · have : y = (1/2) := sub_eq_zero.mp hb
        subst y
        simp
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]

theorem sample2231 : ¬ badFinite (axial (-1) (-1) 0 (-1)) ∧ ¬ badInfinity (axial (-1) (-1) 0 (-1)) ∧
    profile (axial (-1) (-1) 0 (-1)) = (3,2,1,1) := by
  refine ⟨spec2231.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec2231.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec3131 : Spec (axial (-14) 1 2 3)
    {((1/2),0)} {((-2/7),0)} {((3/2),(-5)), ((3/2),5)} := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - (1/2))*(x - (-2/7)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = (1/2) := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = (-2/7) := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (3/2) := by linarith only [hx]
      subst x
      have hh : (y - (-5))*(y - 5) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : y = (-5) := sub_eq_zero.mp hb
        subst y
        simp
      · have : y = 5 := sub_eq_zero.mp hb
        subst y
        simp
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]

theorem sample3131 : ¬ badFinite (axial (-14) 1 2 3) ∧ ¬ badInfinity (axial (-14) 1 2 3) ∧
    profile (axial (-14) 1 2 3) = (3,1,1,2) := by
  refine ⟨spec3131.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec3131.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

theorem spec3132 : Spec (axial (-14) 1 2 (-3))
    {((-1/2),0)} {((-3/2),(-5)), ((-3/2),5)} {((2/7),0)} := by
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨ha,hy|hx⟩ := (axial_zero _ _ _ _ x y).1 he
    · subst y
      have hh : (x - (2/7))*(x - (-1/2)) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : x = (2/7) := sub_eq_zero.mp hb
        subst x
        simp
      · have : x = (-1/2) := sub_eq_zero.mp hb
        subst x
        simp
    · have ht : x = (-3/2) := by linarith only [hx]
      subst x
      have hh : (y - (-5))*(y - 5) = 0 := by nlinarith only [ha]
      rcases mul_eq_zero.mp hh with hb | hb
      · have : y = (-5) := sub_eq_zero.mp hb
        subst y
        simp
      · have : y = 5 := sub_eq_zero.mp hb
        subst y
        simp
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]
  · norm_num [axial_zero,axial_det,axial_tr]

theorem sample3132 : ¬ badFinite (axial (-14) 1 2 (-3)) ∧ ¬ badInfinity (axial (-14) 1 2 (-3)) ∧
    profile (axial (-14) 1 2 (-3)) = (3,1,2,1) := by
  refine ⟨spec3132.hyper, axial_infinity _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [profile, spec3132.counts]
  norm_num [angularTag, Binary.angularClass, Binary.delta, axial, params, Set.ncard_insert_of_notMem]

end Chambers.Potential

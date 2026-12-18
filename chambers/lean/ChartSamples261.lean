import ChartTest261

/-! Rational representatives in distinguished coordinates. -/
open Set
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
set_option maxHeartbeats 1000000

theorem row103_0 : Realized (3,1,0,3) 0 := by
  let f := rect 1100 (-300) 2700 100 (-1800) (-1800) (-1)
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = 100*(x-(-3))*(x-1)*(x-2)*(x-3) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt (-1) 2} ∅ {pt (-1) (-3),pt (-1) 1,pt (-1) 3} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = (-1) by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · norm_num [Mixed,Double,Triple,triple,f,rect_a]

theorem row103_1 : Realized (3,1,0,3) 1 := by
  let f := rect 1100 (-300) (-2700) 100 1800 (-1800) 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = 100*(x-(-3))*(x-1)*(x-2)*(x-3) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 2} ∅ {pt 1 (-3),pt 1 1,pt 1 3} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · norm_num [Mixed,Double,Triple,triple,f,rect_a]

theorem row112_0 : Realized (3,1,1,2) 0 := by
  let f := rect (-90) 10 10 2 (-100) (-12) 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = 2*(x-(-3))*(x-(-2))*(x-(-1))*(x-1) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 (-2)} {pt 1 1} {pt 1 (-3),pt 1 (-1)} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have hb : ¬Back f := by
    unfold Back; rw [h.marks]
    norm_num [rect_tr,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,mixed,hb]

theorem row112_1 : Realized (3,1,1,2) 1 := by
  let f := rect 110 (-10) (-10) 2 100 (-12) 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = 2*(x-(-1))*(x-1)*(x-2)*(x-3) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 2} {pt 1 (-1)} {pt 1 1,pt 1 3} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have hb : Back f := by
    unfold Back; rw [h.marks]
    norm_num [rect_tr,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,mixed,hb]
    norm_num [rect_a,f]

theorem row112_2 : Realized (3,1,1,2) 2 := by
  let f := rect 110 (-10) 10 2 (-100) (-12) (-1)
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = 2*(x-(-1))*(x-1)*(x-2)*(x-3) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt (-1) 2} {pt (-1) (-1)} {pt (-1) 1,pt (-1) 3} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = (-1) by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have hb : Back f := by
    unfold Back; rw [h.marks]
    norm_num [rect_tr,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,mixed,hb]
    norm_num [rect_a,f]

theorem row121_0 : Realized (3,1,2,1) 0 := by
  let f := rect (-90) (-10) (-10) 2 (-100) (-12) 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = 2*(x-(-1))*(x-1)*(x-2)*(x-3) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 2} {pt 1 1,pt 1 3} {pt 1 (-1)} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have hb : ¬Back f := by
    unfold Back; rw [h.marks]
    norm_num [rect_tr,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,mixed,hb]

theorem row121_1 : Realized (3,1,2,1) 1 := by
  let f := rect 110 10 10 2 100 (-12) 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = 2*(x-(-3))*(x-(-2))*(x-(-1))*(x-1) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 (-2)} {pt 1 (-3),pt 1 (-1)} {pt 1 1} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have hb : Back f := by
    unfold Back; rw [h.marks]
    norm_num [rect_tr,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,mixed,hb]
    norm_num [rect_a,f]

theorem row121_2 : Realized (3,1,2,1) 2 := by
  let f := rect 110 10 (-10) 2 (-100) (-12) (-1)
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = 2*(x-(-3))*(x-(-2))*(x-(-1))*(x-1) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt (-1) (-2)} {pt (-1) (-3),pt (-1) (-1)} {pt (-1) 1} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = (-1) by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have hb : Back f := by
    unfold Back; rw [h.marks]
    norm_num [rect_tr,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,mixed,hb]
    norm_num [rect_a,f]

theorem row130_0 : Realized (3,1,3,0) 0 := by
  let f := rect 1100 300 (-2700) 100 (-1800) (-1800) (-1)
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = 100*(x-(-3))*(x-(-2))*(x-(-1))*(x-3) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt (-1) (-2)} {pt (-1) (-3),pt (-1) (-1),pt (-1) 3} ∅ := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = (-1) by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · norm_num [Mixed,Double,Triple,triple,f,rect_a]

theorem row130_1 : Realized (3,1,3,0) 1 := by
  let f := rect 1100 300 2700 100 1800 (-1800) 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = 100*(x-(-3))*(x-(-2))*(x-(-1))*(x-3) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 (-2)} {pt 1 (-3),pt 1 (-1),pt 1 3} ∅ := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · norm_num [Mixed,Double,Triple,triple,f,rect_a]

theorem row202_0 : Realized (3,2,0,2) 0 := by
  let f := rect (235/2) (-5) (-25) (1/2) (-100) 12 (-1)
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-1)*(x-2)*(x-3)*(x-4) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt (-1) 1,pt (-1) 3} ∅ {pt (-1) 2,pt (-1) 4} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = (-1) by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have h1 : ¬SomePos sign1 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign1,pt,f]
  have h2 : ¬SomePos sign2 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign2,rect_ang,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,double,h1,h2]

theorem row202_1 : Realized (3,2,0,2) 1 := by
  let f := rect (-165/2) 5 25 (1/2) 100 12 (-1)
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-(-4))*(x-(-3))*(x-(-2))*(x-(-1)) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt (-1) (-3),pt (-1) (-1)} ∅ {pt (-1) (-4),pt (-1) (-2)} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = (-1) by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have h1 : ¬SomePos sign1 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign1,pt,f]
  have h2 : SomePos sign2 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign2,rect_ang,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,double,h1,h2]

theorem row202_2 : Realized (3,2,0,2) 2 := by
  let f := rect (235/2) (-5) 25 (1/2) 100 12 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-1)*(x-2)*(x-3)*(x-4) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 1,pt 1 3} ∅ {pt 1 2,pt 1 4} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have h1 : SomePos sign1 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign1,pt,f]
  have h2 : ¬SomePos sign2 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign2,rect_ang,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,double,h1,h2]

theorem row202_3 : Realized (3,2,0,2) 3 := by
  let f := rect (-165/2) 5 (-25) (1/2) (-100) 12 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-(-4))*(x-(-3))*(x-(-2))*(x-(-1)) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 (-3),pt 1 (-1)} ∅ {pt 1 (-4),pt 1 (-2)} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have h1 : SomePos sign1 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign1,pt,f]
  have h2 : SomePos sign2 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign2,rect_ang,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,double,h1,h2]

theorem row211_0 : Realized (3,2,1,1) 0 := by
  let f := rect (-5/2) 0 0 (1/2) 0 2 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-(-2))*(x-(-1))*(x-1)*(x-2) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 (-1),pt 1 1} {pt 1 2} {pt 1 (-2)} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have hb : ¬Back f := by
    unfold Back; rw [h.marks]
    norm_num [rect_tr,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,mixed,hb]

theorem row211_1 : Realized (3,2,1,1) 1 := by
  let f := rect (27/2) 0 0 (1/2) 16 2 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-(-2))*(x-(-1))*(x-1)*(x-2) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 (-1),pt 1 1} {pt 1 (-2)} {pt 1 2} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have hb : Back f := by
    unfold Back; rw [h.marks]
    norm_num [rect_tr,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,mixed,hb]
    norm_num [rect_a,f]

theorem row211_2 : Realized (3,2,1,1) 2 := by
  let f := rect (27/2) 0 0 (1/2) (-16) 2 (-1)
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-(-2))*(x-(-1))*(x-1)*(x-2) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt (-1) (-1),pt (-1) 1} {pt (-1) (-2)} {pt (-1) 2} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = (-1) by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have hb : Back f := by
    unfold Back; rw [h.marks]
    norm_num [rect_tr,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,mixed,hb]
    norm_num [rect_a,f]

theorem row220_0 : Realized (3,2,2,0) 0 := by
  let f := rect (235/2) 5 25 (1/2) (-100) 12 (-1)
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-(-4))*(x-(-3))*(x-(-2))*(x-(-1)) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt (-1) (-3),pt (-1) (-1)} {pt (-1) (-4),pt (-1) (-2)} ∅ := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = (-1) by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have h1 : ¬SomePos sign1 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign1,pt,f]
  have h2 : ¬SomePos sign2 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign2,rect_ang,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,double,h1,h2]

theorem row220_1 : Realized (3,2,2,0) 1 := by
  let f := rect (-165/2) (-5) (-25) (1/2) 100 12 (-1)
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-1)*(x-2)*(x-3)*(x-4) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt (-1) 1,pt (-1) 3} {pt (-1) 2,pt (-1) 4} ∅ := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = (-1) by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have h1 : ¬SomePos sign1 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign1,pt,f]
  have h2 : SomePos sign2 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign2,rect_ang,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,double,h1,h2]

theorem row220_2 : Realized (3,2,2,0) 2 := by
  let f := rect (235/2) 5 (-25) (1/2) 100 12 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-(-4))*(x-(-3))*(x-(-2))*(x-(-1)) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 (-3),pt 1 (-1)} {pt 1 (-4),pt 1 (-2)} ∅ := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have h1 : SomePos sign1 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign1,pt,f]
  have h2 : ¬SomePos sign2 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign2,rect_ang,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,double,h1,h2]

theorem row220_3 : Realized (3,2,2,0) 3 := by
  let f := rect (-165/2) (-5) 25 (1/2) (-100) 12 1
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have hpoly (x : ℝ) : quartic f x = (1/2)*(x-1)*(x-2)*(x-3)*(x-4) := by
    unfold f; rw [rect_q]; ring
  have h : Test f {pt 1 1,pt 1 3} {pt 1 2,pt 1 4} ∅ := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · intro p hp
      have he := hform.1.four (show f 6 = 1 by rfl) (by norm_num) (by norm_num) hpoly hp
      simp only [mem_insert_iff,mem_singleton_iff] at *
      tauto
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,pt,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  have h1 : SomePos sign1 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign1,pt,f]
  have h2 : SomePos sign2 f := by
    unfold SomePos; rw [h.marks]
    norm_num [sign2,rect_ang,pt,f]
  apply h.realize
  · norm_num [pt,Prod.ext_iff,ncard_insert_of_notMem]
  · simp [Mixed,Double,Triple,double,h1,h2]

theorem row020 : Realized (3,0,2,0) 0 := by
  let f := rect 1 (3) 0 4 0 (-1) 0
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have h : Test f ∅ {(0,1),(0,-1)} ∅ := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · rintro ⟨x,y⟩ hp
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      simp [f,rect_vel] at h1 h2
      rcases h2 with hx|hy
      · subst x
        have he : (y-1)*(y+1) = 0 := by linarith only [h1]
        rcases mul_eq_zero.mp he with ha|ha
        · simp [sub_eq_zero.mp ha]
        simp [eq_neg_of_add_eq_zero_left ha]
      subst y
      linarith only [h1,sq_nonneg (8*x+(3))]
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  apply h.realize
  · norm_num [Prod.ext_iff,ncard_insert_of_notMem]
  · norm_num [Mixed,Double,Triple]

theorem row002 : Realized (3,0,0,2) 0 := by
  let f := rect 1 (-3) 0 4 0 (-1) 0
  have hform : Form f := (rect_form _ _ _ _ _ _ _).2 (by norm_num)
  have h : Test f ∅ ∅ {(0,1),(0,-1)} := by
    refine ⟨hform,?_,?_,?_,?_⟩
    · rintro ⟨x,y⟩ hp
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      simp [f,rect_vel] at h1 h2
      rcases h2 with hx|hy
      · subst x
        have he : (y-1)*(y+1) = 0 := by linarith only [h1]
        rcases mul_eq_zero.mp he with ha|ha
        · simp [sub_eq_zero.mp ha]
        simp [eq_neg_of_add_eq_zero_left ha]
      subst y
      linarith only [h1,sq_nonneg (8*x+(-3))]
    all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
    all_goals norm_num [f,rect_vel,rect_det,rect_tr,Prod.ext_iff]
  apply h.realize
  · norm_num [Prod.ext_iff,ncard_insert_of_notMem]
  · norm_num [Mixed,Double,Triple]

end Chambers.Chart

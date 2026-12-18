import Outer261

/-! A saddle has exactly two projective eigendirections. At most one
other equilibrium can lie on each line through a simple zero. -/
open Set Filter
noncomputable section
namespace Chambers.Axes
open Chambers.Affine
variable {f : Coeff} {p u v : Plane}

theorem pair (M : Matrix2) (hh : 4*determinant M < trace M^2) :
    ∃ u v, wedge u v ≠ 0 ∧ wedge u (act M u) = 0 ∧ wedge v (act M v) = 0 ∧
      ∀ w, wedge w (act M w) = 0 → wedge u w = 0 ∨ wedge v w = 0 := by
  by_cases ha : M.2.1 = 0
  · have hn : M.1.1 ≠ M.2.2 := by
      intro he
      unfold trace determinant wedge at hh
      rw [he,ha] at hh
      linarith only [hh]
    refine ⟨(0,1),(M.1.1-M.2.2,M.1.2),?_,?_,?_,?_⟩
    · simp [wedge,Ne.symm hn,sub_eq_zero]
    · simp [wedge,act,ha]
    · simp [wedge,act,ha]; ring
    intro w hw
    apply mul_eq_zero.mp
    unfold wedge act at *
    rw [ha] at hw
    linear_combination hw
  let s := Real.sqrt (trace M^2-4*determinant M)
  have hs : s^2 = trace M^2-4*determinant M := Real.sq_sqrt (sub_pos.mpr hh).le
  have ht : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hh)
  let u := (2*M.2.1,M.2.2-M.1.1+s)
  let v := (2*M.2.1,M.2.2-M.1.1-s)
  unfold trace determinant wedge at hs
  refine ⟨u,v,?_,?_,?_,?_⟩
  · have he : wedge u v = -4*M.2.1*s := by unfold wedge u v; ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) ht.ne'
  · unfold wedge act u
    linear_combination -M.2.1*hs
  · unfold wedge act v
    linear_combination -M.2.1*hs
  intro w hw
  apply mul_eq_zero.mp
  unfold wedge act at *
  unfold u v
  linear_combination -4*M.2.1*hw-w.1^2*hs

theorem pair_zero (hh : 4*det f p < tr f p^2) :
    ∃ u v, wedge u v ≠ 0 ∧ Collar.rotation f p u = 0 ∧ Collar.rotation f p v = 0 ∧
      ∀ w, Collar.rotation f p w = 0 → wedge u w = 0 ∨ wedge v w = 0 :=
  pair (jac f p) (by rwa [determinant_jac,trace_jac])

theorem wedge_ne_left (h : wedge u v ≠ 0) : u ≠ 0 := by intro he; simp [wedge,he] at h

theorem wedge_ne_right (h : wedge u v ≠ 0) : v ≠ 0 := by intro he; simp [wedge,he] at h

theorem different {a : Plane} (h : wedge u v ≠ 0) (ha : a ≠ 0) :
    wedge u a ≠ 0 ∨ wedge v a ≠ 0 := by
  by_contra! hc
  obtain ⟨t,rfl⟩ := Equator.proportional (wedge_ne_left h) hc.1
  have ht : t ≠ 0 := by intro he; simp [he] at ha
  apply mul_ne_zero ht h
  have he := hc.2
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linear_combination -he

theorem hom_scale (f : Coeff) (v : Plane) (t : ℝ) :
    hom f (t • v) 0 = t^2 • hom f v 0 := by ext <;> simp [hom] <;> ring

theorem quadratic_ray (hv : vel f p = 0) (v : Plane) (t : ℝ) :
    vel f (p + t • v) = t • (act (jac f p) v + t • hom f v 0) := by
  rw [Collar.expansion,hv,zero_add,act_scale,hom_scale,smul_add,smul_smul,pow_two]

theorem at_most_one (hv : vel f p = 0) (hd : det f p ≠ 0) (hn : v ≠ 0) :
    {q | vel f q = 0 ∧ q ≠ p ∧ wedge v (q-p) = 0}.Subsingleton := by
  have hh {q : Plane} (hv' : vel f q = 0) (hn' : q ≠ p) (hw : wedge v (q-p) = 0) :
      ∃ t : ℝ, q = p+t • v ∧ act (jac f p) v + t • hom f v 0 = 0 := by
    obtain ⟨t,ht⟩ := Equator.proportional hn hw
    have hq : q = p+t • v := by rw [←ht]; abel
    have ht' : t ≠ 0 := by intro h; simp [h] at hq; exact hn' hq
    rw [hq,quadratic_ray hv] at hv'
    exact ⟨t,hq,(smul_eq_zero.mp hv').resolve_left ht'⟩
  rintro q ⟨hq,hqn,hqw⟩ r ⟨hr,hrn,hrw⟩
  obtain ⟨s,rfl,hs⟩ := hh hq hqn hqw
  obtain ⟨t,rfl,ht⟩ := hh hr hrn hrw
  have hh' : hom f v 0 ≠ 0 := by
    intro he
    rw [he,smul_zero,add_zero] at hs
    have hu := inv_act (jac f p) v (by rwa [determinant_jac])
    rw [hs,act_zero] at hu
    exact hn hu.symm
  have hv' : (s-t) • hom f v 0 = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel (hs.trans ht.symm)
  rw [sub_eq_zero.mp ((smul_eq_zero.mp hv').resolve_right hh')]

end Chambers.Axes
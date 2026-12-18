import CubicClean261
open Set
noncomputable section
namespace Chambers.CubicWitness
open Wall Sector

def C (t : ℝ) := t^3+28*t^2+6*t-2

theorem angle (v : Plane) : ang F v = v.1^3+28*v.1^2*v.2+6*v.1*v.2^2-2*v.2^3 := by
  simp [ang,hom,F,Double.secant]; ring

theorem rotation (v : Plane) : rot (arg F) v = v.1^2+28*v.1*v.2+10*v.2^2 := by
  simp [rot,arg,F,Double.secant,Affine.jac,Affine.act,Affine.wedge]; ring

theorem clean_sign : stable true (arg F) := by
  intro v hv hp he
  change ang F v = 0 at hv
  change 0 < pole F v at hp
  rw [angle] at hv
  rw [rotation] at he
  have hn : v.2 ≠ 0 := by
    intro hx
    have he' : v.1 = 0 := by simpa [hx] using he
    simp [pole,turn,he',hx] at hp
  have hh : v.2^2*(2*v.1+v.2)=0 := by
    linear_combination (v.1*he-hv)/2
  have hx : v.1 = -v.2/2 := by linarith [(mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hn)]
  rw [hx] at he
  linarith only [he,sq_pos_of_ne_zero hn]

theorem up : rise (arg F) := by
  have hc : Continuous C := by unfold C; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (-28:ℝ) ≤ -27)
    hc.continuousOn (show (0:ℝ) ∈ Icc (C (-28)) (C (-27)) by norm_num [C])
  have hg : ang F (t,1) = 0 := by rw [angle]; simpa [C] using he
  have htn : t < 0 := by linarith [ht.2]
  have hq : t * (t^2+28*t+6) = 2 := by unfold C at he; linarith
  have ha : t^2+28*t+6 < 0 := neg_of_mul_pos_right (by rw [hq]; norm_num) htn.le
  have hb : -1 < t^2+28*t+6 := by
    by_contra! hh
    have h := mul_le_mul_of_nonpos_left hh htn.le
    rw [hq] at h
    linarith [ht.2]
  have hu : 0 < 3*t^2+56*t+6 := by nlinarith [ht.2,sq_nonneg (t+27)]
  have hv : 0 < 1+t^2 := by positivity
  refine ⟨(t,1),hg,?_,?_⟩
  · change 0 < turn F (t,1)*radial F ((t,1),0)
    have he' : turn F (t,1) = -(1+t^2)*(3*t^2+56*t+6) := by
      simp [turn,F,Double.secant]
      unfold C at he
      linear_combination 3*t*he
    have hh : radial F ((t,1),0) = (1+t^2)*(t^2+28*t-5) := by
      simp [radial,F,Double.secant,hom]
      unfold C at he
      linear_combination -t*he
    rw [he',hh]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hv) hu)
      (mul_neg_of_pos_of_neg hv (by linarith))
  rw [rotation]; dsimp only; linarith

theorem realized : Wall.result (-1) 3 true true := by
  have hd : Hopf.first F 0 < 0 := by rw [F,Hopf.secant_first]; norm_num
  refine earned clean (Hopf.cubic clean.zero clean.trace clean.positive hd.ne) hd
    (by norm_num [Affine.jac,F,Double.secant]) lifted rfl at_one.1 ?_ ?_ ?_
  · rw [F,first_image]; norm_num
  · rw [F,first_image]; norm_num
  exact fun _ => ⟨clean_sign,iff_of_true up rfl⟩

end Chambers.CubicWitness

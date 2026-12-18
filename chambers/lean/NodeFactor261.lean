import Directions261

/-! A homogeneous cubic of negative discriminant factors into one
real linear form times a definite quadratic normalized to take the
value one at the vertical direction. -/
open Set
namespace Chambers.Node
noncomputable section

def Q (a b : ℝ) (p : Plane) := a*p.1^2 + b*p.1*p.2 + p.2^2

theorem Q_pos {a b : ℝ} (h : b^2 < 4*a) {p : Plane} (hp : p ≠ 0) : 0 < Q a b p := by
  rcases p with ⟨x,y⟩
  by_cases he : x = 0
  · simpa [Q,he] using sq_pos_of_ne_zero (by rintro rfl; exact hp (by simp [he]) : y ≠ 0)
  unfold Q
  nlinarith only [mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero he),sq_nonneg (2*y+b*x)]

private theorem delta_factor (a b u v : ℝ) :
    Binary.delta (a*u) (a*v+b*u) (u+b*v) v = (b^2-4*a)*(Q a b (v,-u))^2 := by
  unfold Binary.delta Q
  ring

private theorem algebraic_factor (x y z w : ℝ) (hd : Binary.delta x y z w < 0) :
    ∃ a b u v, x=a*u ∧ y=a*v+b*u ∧ z=u+b*v ∧ w=v := by
  by_cases hw : w = 0
  · subst w
    have hz : z ≠ 0 := by intro he; simp [he,Binary.delta] at hd
    refine ⟨x/z,y/z,z,0,?_,?_,?_,rfl⟩ <;> simp [hz]
  obtain ⟨t,ht⟩ := Binary.real_root (b:=z) (c:=y) (d:=x) hw
  let u := -w*t
  let b := (z-u)/w
  let a := (y-b*u)/w
  have h₁ : z=u+b*w := by unfold b; field_simp; ring
  have h₂ : y=a*w+b*u := by unfold a; field_simp; ring
  have h₃ : u+w*t=0 := by unfold u; ring
  refine ⟨a,b,u,w,?_,h₂,h₁,rfl⟩
  unfold Binary.cubic at ht
  linear_combination ht - t*h₂ - t^2*h₁ - (a+b*t+t^2)*h₃

def Factored (f : Coeff) (a b : ℝ) : Prop :=
  ∃ u v : ℝ, ∀ p : Plane, ang f p = Q a b p * (u*p.1 + v*p.2)

theorem has_Q {f : Coeff} (hd : delta f < 0) :
    ∃ a b, b^2 < 4*a ∧ Factored f a b := by
  obtain ⟨a,b,u,v,h₁,h₂,h₃,h₄⟩ := algebraic_factor _ _ _ _ hd
  change f 9 = _ at h₁
  change f 10 - f 3 = _ at h₂
  change f 11 - f 4 = _ at h₃
  change -f 5 = v at h₄
  rw [delta,h₁,h₂,h₃,h₄,delta_factor] at hd
  refine ⟨a,b,?_,u,v,?_⟩
  · by_contra! hh
    exact hd.not_ge (mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg _))
  · rintro ⟨x,y⟩
    rw [ang_cubic,h₁,h₂,h₃,h₄]
    unfold Binary.cubic Q
    ring

theorem factored_delta {f : Coeff} {a b : ℝ} (h : Factored f a b) (hd : b^2 < 4*a)
    (hl : LeadingRegular f) : delta f < 0 := by
  obtain ⟨u,v,h⟩ := h
  have hp := h (1,0)
  have hq := h (0,1)
  have hr := h (1,1)
  have hs := h (-1,1)
  simp only [ang_cubic,Q,Binary.cubic] at hp hq hr hs
  have h₁ : f 9=a*u := by linarith only [hp]
  have h₂ : f 10-f 3=a*v+b*u := by linarith only [hr,hs,hq]
  have h₃ : f 11-f 4=u+b*v := by linarith only [hr,hs,hp]
  have h₄ : -f 5=v := by linarith only [hq]
  have hn : ((v,-u):Plane) ≠ 0 := by
    intro he
    have hv : v=0 := congrArg Prod.fst he
    have hu : u=0 := neg_eq_zero.mp (congrArg Prod.snd he)
    simp only [hv,hu,mul_zero,add_zero,sub_eq_zero,neg_eq_zero] at h₁ h₂ h₃ h₄
    have hx : f 3 ≠ 0 := by
      intro h'
      exact hl (1,0) (by simp) (by simp [hom,h₁,h'])
    apply hl (-f 4,f 3) (by intro h'; exact hx (congrArg Prod.snd h'))
    ext <;> simp [hom,h₁,h₂,h₃,h₄] <;> ring
  rw [delta,h₁,h₂,h₃,h₄,delta_factor]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hd) (sq_pos_of_pos (Q_pos hd hn))

end
end Chambers.Node

import Equator261

/-! Two distinct leading angular directions imply the presence of
at least one non-saddle direction. -/
open Set
noncomputable section
namespace Chambers.Equator
open Chambers.Affine
variable {f : Coeff} {p q : Plane}

private def vec (u : Option ℝ) : Plane := u.elim (1,0) fun x => (x,1)

theorem two (hi : ¬badInfinity f) (hn : angularTag f = 3) :
    ∃ p q, wedge p q ≠ 0 ∧ ang f p = 0 ∧ ang f q = 0 := by
  have hd := count_dirs ((infinity_regular_iff f).mp hi).2
  rw [hn] at hd
  have hh : ¬∀ a b, a ∈ dirs f → b ∈ dirs f → a = b := by
    intro he
    have h := encard_le_one_iff.mpr he
    rw [hd] at h
    norm_num at h
  push Not at hh
  obtain ⟨u,v,hu,hv,hn⟩ := hh
  refine ⟨vec u,vec v,?_,hu,hv⟩
  cases u <;> cases v <;> simp [vec,wedge,sub_eq_zero] at *
  assumption

private theorem horizontal_node (ha : ang f (1,0) = 0)
    (hs : 0 < turn f (1,0)*radial f ((1,0),0)) (hq : ang f q = 0) (hn : q.2 ≠ 0) :
    ∃ p, p ≠ 0 ∧ ang f p = 0 ∧ turn f p * radial f (p,0) ≤ 0 := by
  by_contra! hh
  obtain ⟨x,y⟩ := q
  have hz : f 9 = 0 := by simpa [ang,hom] using ha
  have hs' : 0 < f 3*(f 10-f 3) := by simpa [turn,radial,hom,mul_comm] using hs
  have he : 0 < f 10*(f 10-f 3) := by nlinarith only [hs',sq_nonneg (f 10-f 3)]
  let d := f 10 - f 3
  let b := f 11 - f 4
  have hd : d ≠ 0 := right_ne_zero_of_mul he.ne'
  have hq' (x : ℝ) : ang f (x,y) = y*Binary.quad d b (-f 5) x y := by
    unfold ang hom d b Binary.quad
    rw [hz]
    ring
  have test (x : ℝ) (hx : Binary.quad d b (-f 5) x y = 0) :
      (2*d*x+b*y)*(f 10*x+f 11*y) < 0 := by
    have hv := hh (x,y) (fun h => hn (congrArg Prod.snd h)) (by rw [hq',hx,mul_zero])
    unfold d b Binary.quad at hx
    have h₁ : turn f (x,y) = -(x^2+y^2)*(2*d*x+b*y) := by
      unfold turn d b
      rw [hz]
      linear_combination 3*x*hx
    have h₂ : radial f ((x,y),0) = (x^2+y^2)*(f 10*x+f 11*y) := by
      unfold radial hom
      rw [hz]
      linear_combination -x*hx
    rw [h₁,h₂] at hv
    by_contra! h
    nlinarith only [hv,mul_nonneg (sq_nonneg (x^2+y^2)) h]
  rw [hq'] at hq
  have hx := (mul_eq_zero.mp hq).resolve_left hn
  let z := -x-b*y/d
  have hw : d*(x+z)+b*y = 0 := by unfold z; field_simp; ring
  have hy : Binary.quad d b (-f 5) z y = 0 := by
    unfold Binary.quad at hx ⊢
    linear_combination hx+(z-x)*hw
  have h₁ := test x hx
  have h₂ := test z hy
  rw [show 2*d*x+b*y = d*(x-z) by linarith only [hw]] at h₁
  rw [show 2*d*z+b*y = d*(z-x) by linarith only [hw]] at h₂
  change 0 < f 10*d at he
  nlinarith only [h₁,h₂,mul_nonneg he.le (sq_nonneg (x-z))]

theorem node_of_two (ha : ang f p = 0) (hb : ang f q = 0) (hn : wedge p q ≠ 0) :
    ∃ v, v ≠ 0 ∧ ang f v = 0 ∧ turn f v * radial f (v,0) ≤ 0 := by
  have hp : p ≠ 0 := by intro h; simp [h,wedge] at hn
  by_cases hd : turn f p * radial f (p,0) ≤ 0
  · exact ⟨p,hp,ha,hd⟩
  let M : Matrix2 := (p,perp p)
  have hm : determinant M ≠ 0 := by
    change wedge p (perp p) ≠ 0
    rw [wedge_perp]
    exact (sq_pos hp).ne'
  have h₁ : act M (1,0) = p := by simp [M,act]
  have h₂ : act (inv M) p = (1,0) := by rw [←h₁,inv_act M _ hm]
  let g := change (inv M) 0 f
  have h : Pushes (inv M) 0 f g := change_spec _ _ _ (inv_nondegenerate M hm)
  have hr := h.angular p
  rw [h₂,ha,mul_zero] at hr
  have hr' := h.positive_ratio hp ha (lt_of_not_ge hd)
  rw [h₂] at hr'
  have hq := act_wedge (inv M) p q
  rw [h₂] at hq
  have hq' : (act (inv M) q).2 ≠ 0 := by
    have ht := hq.trans_ne (mul_ne_zero h.nonsingular hn)
    simpa only [wedge,one_mul,zero_mul,sub_zero] using ht
  obtain ⟨v,hv,hh,hj⟩ := horizontal_node hr hr' (by rw [h.angular,hb,mul_zero]) hq'
  have hw : act M v ≠ 0 := by
    intro he
    have := inv_act M v hm
    rw [he,act_zero] at this
    exact hv this.symm
  have hv' := h.angular (act M v)
  rw [inv_act M _ hm,hh] at hv'
  have hzero := (mul_eq_zero.mp hv'.symm).resolve_left h.nonsingular
  refine ⟨act M v,hw,hzero,?_⟩
  by_contra! he
  have ht := h.positive_ratio hw hzero he
  rw [inv_act M _ hm] at ht
  exact hj.not_gt ht

theorem has_node (hi : ¬badInfinity f) (hn : angularTag f = 3) :
    ∃ v, v ≠ 0 ∧ ang f v = 0 ∧ turn f v * radial f (v,0) ≤ 0 := by
  obtain ⟨p,q,h,hp,hq⟩ := two hi hn
  exact node_of_two hp hq h

end Chambers.Equator
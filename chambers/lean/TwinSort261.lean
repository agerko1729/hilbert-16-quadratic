import TwinRoots261

/-! In the three-direction region exactly one or all three
pairwise root products exceed the secant threshold. -/
open Set
noncomputable section
namespace Chambers.Twin
variable {v u i r x y : ℝ} {a : Pair}

def signed (v u i r x y : ℝ) := real v u (i*r) (i*x) (i*y)
theorem signed_rx (v u i r x y : ℝ) : signed v u i r x y = signed v u i x r y :=
  real_rx _ _ _ _ _
theorem signed_xy (v u i r x y : ℝ) : signed v u i r x y = signed v u i r y x :=
  real_xy _ _ _ _ _
theorem square (hi : i^2 = 1) (x y : ℝ) : (i*x)*(i*y) = x*y := by
  linear_combination x*y*hi

theorem oriented (h : u < x*y) (hu : 0 < u) :
    ∃ i a b c : ℝ, i^2 = 1 ∧ 0 < b ∧ 0 < c ∧ u < b*c ∧
      real v u r x y = signed v u i a b c := by
  rcases mul_pos_iff.mp (hu.trans h) with hp|hp
  · exact ⟨1,r,x,y,by norm_num,hp.1,hp.2,h,by simp [signed]⟩
  exact ⟨-1,-r,-x,-y,by norm_num,neg_pos.mpr hp.1,neg_pos.mpr hp.2,
    by simpa using h,by simp [signed]⟩

theorem two (hv : 0 < v) (hu : 0 < u) (hs : 0 < (real v u r x y).cross) :
    ∃ i a b c : ℝ, i^2 = 1 ∧ 0 < b ∧ 0 < c ∧ u < b*c ∧
      real v u r x y = signed v u i a b c := by
  by_cases hh : u < x*y
  · exact oriented hh hu
  by_cases hh' : u < r*y
  · rw [real_rx]; exact oriented hh' hu
  by_cases hh'' : u < r*x
  · rw [real_xy,real_rx]; exact oriented hh'' hu
  have hd := mul_pos (sq_pos_of_pos hu) hs
  rw [real_id hu.ne'] at hd
  exact (hd.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr (le_of_not_gt hh)))
    (sub_nonpos.mpr (le_of_not_gt hh''))) (sub_nonpos.mpr (le_of_not_gt hh')))).elim

def Sector (a : Pair) (v u i : ℝ) := ∃ r x y : ℝ, a = signed v u i r x y ∧
    0 < x ∧ x < y ∧ u < x*y ∧ (y < r ∨ r*y < u)

theorem sort (hv : 0 < v) (hu : 0 < u) (hi : i^2 = 1) (hx : 0 < x) (hy : 0 < y) (hp : u < x*y)
    (hs : (signed v u i r x y).Ready) : Sector (signed v u i r x y) v u i := by
  have he := hs.2.2
  rw [signed,real_delta hu.ne'] at he
  have h₁ : x ≠ y := by intro h; simp [h] at he
  have h₂ : r ≠ x := by intro h; simp [h] at he
  have h₃ : r ≠ y := by intro h; simp [h] at he
  have hd := mul_pos (sq_pos_of_pos hu) hs.2.1
  rw [signed,real_id hu.ne',square hi,square hi,square hi,mul_assoc] at hd
  have ht := pos_of_mul_pos_right hd (mul_pos hv (sub_pos.mpr hp)).le
  have hg (x y r : ℝ) (hx : 0 < x) (hy : x < y) (hp : u < x*y)
      (h₂ : r ≠ x) (h₃ : r ≠ y) (ht : 0 < (r*x-u)*(r*y-u)) :
      Sector (signed v u i r x y) v u i := by
    rcases mul_pos_iff.mp ht with ht|ht
    swap
    · exact ⟨r,x,y,rfl,hx,hy,hp,.inr (sub_neg.mp ht.2)⟩
    have hr := pos_of_mul_pos_left (hu.trans (sub_pos.mp ht.1)) hx.le
    rcases lt_or_gt_of_ne h₃ with h|h
    swap
    · exact ⟨r,x,y,rfl,hx,hy,hp,.inl h⟩
    rcases lt_or_gt_of_ne h₂ with h'|h'
    · exact ⟨y,r,x,by rw [signed_xy,signed_rx],hr,h',sub_pos.mp ht.1,.inl hy⟩
    exact ⟨y,x,r,by rw [signed_xy,signed_rx,signed_xy],hx,h',
      by rw [mul_comm]; exact sub_pos.mp ht.1,.inl h⟩
  rcases lt_or_gt_of_ne h₁ with h|h
  · exact hg x y r hx h hp h₂ h₃ ht
  rw [signed_xy]
  exact hg y x r hy h (by rwa [mul_comm]) h₃ h₂ (by rwa [mul_comm])

theorem sector_of_three (h : a.Ready) (hz : a.ρ = 0) (ha : angularTag a.top = 3) :
    ∃ v u i, 0 < v ∧ 0 < u ∧ i^2 = 1 ∧ Sector a v u i := by
  obtain ⟨v,u,r,x,y,hv,hu,rfl⟩ := factor_three h hz ha
  obtain ⟨i,r',x',y',hi,hx,hy,hp,he⟩ := two hv hu h.2.1
  rw [he] at h ⊢
  exact ⟨v,u,i,hv,hu,hi,sort hv hu hi hx hy hp h⟩

theorem sector_ready (hv : 0 < v) (hu : 0 < u) (hi : i^2 = 1) (hx : 0 < x) (hy : x < y)
    (hp : u < x*y) (h : y < r ∨ r*y < u) : (signed v u i r x y).Ready := by
  have hi' : i ≠ 0 := fun h => by simp [h] at hi
  have hy' := hx.trans hy
  have hxy : r ≠ x ∧ r ≠ y ∧ 0 < (r*x-u)*(r*y-u) := by
    rcases h with h|h
    · have ht : x*y < r*x := by rw [mul_comm x]; exact mul_lt_mul_of_pos_right h hx
      have hu := mul_lt_mul_of_pos_right (hy.trans h) hy'
      exact ⟨(hy.trans h).ne',h.ne',mul_pos (sub_pos.mpr (hp.trans ht)) (sub_pos.mpr (hp.trans hu))⟩
    have ht := lt_of_mul_lt_mul_right (h.trans hp) hy'.le
    have hh : r*x < u := by
      rcases le_total r 0 with hh|hh
      · exact (mul_nonpos_of_nonpos_of_nonneg hh hx.le).trans_lt hu
      exact (mul_le_mul_of_nonneg_left hy.le hh).trans_lt h
    exact ⟨ht.ne,(ht.trans hy).ne,mul_pos_of_neg_of_neg (sub_neg.mpr hh) (sub_neg.mpr h)⟩
  refine ⟨⟨mul_pos hv hu,hv,by simp [signed,real,raw]⟩,?_,?_⟩
  · apply pos_of_mul_pos_right _ (sq_nonneg u)
    rw [signed,real_id hu.ne',square hi,square hi,square hi,mul_assoc]
    exact mul_pos (mul_pos hv (sub_pos.mpr hp)) hxy.2.2
  rw [signed,real_delta hu.ne']
  have hn (a b : ℝ) (h : a ≠ b) : (i*a-i*b)^2 ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (fun he => h (mul_left_cancel₀ hi' he)))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hv.ne') (hn _ _ hy.ne))
    (hn _ _ hxy.1)) (hn _ _ hxy.2.1)

end Chambers.Twin

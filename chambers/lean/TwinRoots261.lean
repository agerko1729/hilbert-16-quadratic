import TwinSection261

/-! Factor the angular cubic in the chart based on the secant.
In these coordinates the leading resultant factors in terms of
pairwise products of the roots. -/
open Set
noncomputable section
namespace Chambers.Twin
variable {v u B C r x y : ℝ} {a : Pair}

def raw (v u r B C : ℝ) : Pair := ⟨v*u,v,0,r*C/u,-v*(B+r),v*(C+B*r-u)⟩

@[ext] theorem Pair.ext {a b : Pair} (h1 : a.g = b.g) (h2 : a.v = b.v)
    (h3 : a.ρ = b.ρ) (h4 : a.μ = b.μ) (h5 : a.β = b.β) (h6 : a.c = b.c) : a = b := by
  cases a; cases b
  simp_all

theorem factor (ha : a.Good) (hz : a.ρ = 0) :
    ∃ v u r B C, 0 < v ∧ 0 < u ∧ a = raw v u r B C := by
  obtain ⟨r,hr⟩ := Binary.real_root (b:=a.β) (c:=a.c+a.g) (d:=-a.g*a.μ) ha.2.1.ne'
  simp [Binary.cubic] at hr
  let B := -a.β/a.v - r
  let C := (a.c+a.g)/a.v - B*r
  refine ⟨a.v,a.g/a.v,r,B,C,ha.2.1,div_pos ha.1 ha.2.1,?_⟩
  ext <;> simp only [raw,hz,C,B]
  all_goals field_simp [ha.1.ne',ha.2.1.ne']
  all_goals linarith only [hr]

theorem angular_id (hu : u ≠ 0) (e : ℝ) :
    delta ((raw v u r B C).form e) = v^4*(B^2-4*C)*(r^2-B*r+C)^2 := by
  simp [delta,Pair.form,raw,Binary.delta]; field_simp; ring

theorem cross_id (hu : u ≠ 0) :
    u^2*(raw v u r B C).cross = v*(C-u)*(r^2*C-r*B*u+u^2) := by
  simp [Pair.cross,raw]; field_simp; ring

theorem positive_quad (h : B^2 < 4*C) : 0 < r^2-B*r+C :=
  by linarith only [h,sq_nonneg (2*r-B)]

theorem complex_factor (h : B^2 < 4*C) (hu : 0 < u) : 0 < r^2*C-r*B*u+u^2 := by
  by_cases hr : r = 0
  · simpa [hr] using sq_pos_of_pos hu
  linarith only [mul_pos (sq_pos_of_ne_zero hr) (sub_pos.mpr h),sq_nonneg (r*B-2*u)]

theorem one_ready (hv : 0 < v) (hu : 0 < u) (h : B^2 < 4*C) (hc : u < C) :
    (raw v u r B C).Ready := by
  refine ⟨⟨mul_pos hv hu,hv,by simp [raw]⟩,?_,?_⟩
  · apply pos_of_mul_pos_right _ (sq_nonneg u)
    rw [cross_id hu.ne']
    exact mul_pos (mul_pos hv (sub_pos.mpr hc)) (complex_factor h hu)
  rw [angular_id hu.ne']
  exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hv _) (sub_neg.mpr h))
    (sq_pos_of_pos (positive_quad h))).ne

def real (v u r x y : ℝ) := raw v u r (x+y) (x*y)

theorem real_id (hu : u ≠ 0) :
    u^2*(real v u r x y).cross = v*(x*y-u)*(r*x-u)*(r*y-u) := by
  rw [real,cross_id hu]; ring

theorem real_delta (hu : u ≠ 0) (e : ℝ) :
    delta ((real v u r x y).form e) = v^4*(x-y)^2*(r-x)^2*(r-y)^2 := by
  rw [real,angular_id hu]; ring

theorem real_rx (v u r x y : ℝ) : real v u r x y = real v u x r y := by
  ext <;> simp only [real,raw] <;> ring

theorem real_xy (v u r x y : ℝ) : real v u r x y = real v u r y x := by
  unfold real; rw [add_comm x,mul_comm x]

theorem factor_one (h : a.Ready) (hz : a.ρ = 0) (ha : angularTag a.top = 1) :
    ∃ v u r B C, 0 < v ∧ 0 < u ∧ B^2 < 4*C ∧ u < C ∧ a = raw v u r B C := by
  obtain ⟨v,u,r,B,C,hv,hu,rfl⟩ := factor h.1 hz
  have hd : delta ((raw v u r B C).form 0) < 0 := by
    change (if 0 < delta ((raw v u r B C).form _) then 3 else 1) = (1:ℕ) at ha
    rw [Pair.delta_eq _ 0 _] at ha
    split at ha
    · omega
    exact lt_of_le_of_ne (le_of_not_gt (by assumption)) h.2.2
  rw [angular_id hu.ne'] at hd
  have hq := neg_of_mul_neg_left hd (sq_nonneg _)
  have hb := sub_neg.mp (neg_of_mul_neg_right hq (pow_pos hv 4).le)
  have hc := mul_pos (sq_pos_of_pos hu) h.2.1
  rw [cross_id hu.ne'] at hc
  have ht := pos_of_mul_pos_left hc (complex_factor hb hu).le
  exact ⟨v,u,r,B,C,hv,hu,hb,sub_pos.mp (pos_of_mul_pos_right ht hv.le),rfl⟩

theorem factor_three (h : a.Ready) (hz : a.ρ = 0) (ha : angularTag a.top = 3) :
    ∃ v u r x y, 0 < v ∧ 0 < u ∧ a = real v u r x y := by
  obtain ⟨v,u,r,B,C,hv,hu,rfl⟩ := factor h.1 hz
  change (if 0 < delta ((raw v u r B C).form _) then 3 else 1) = (3:ℕ) at ha
  rw [angular_id hu.ne'] at ha
  have hb : 4*C ≤ B^2 := by
    by_contra! ht
    have he := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_pos hv 4).le
      (sub_nonpos.mpr ht.le)) (sq_nonneg (r^2-B*r+C))
    rw [ite_eq_right he.not_gt] at ha; omega
  let d := Real.sqrt (B^2-4*C)
  have he : d^2 = B^2 - 4*C := Real.sq_sqrt (sub_nonneg.mpr hb)
  refine ⟨v,u,r,(B+d)/2,(B-d)/2,hv,hu,?_⟩
  rw [real,show (B+d)/2+(B-d)/2 = B by ring,
    show (B+d)/2*((B-d)/2) = C by linarith only [he]]

end Chambers.Twin

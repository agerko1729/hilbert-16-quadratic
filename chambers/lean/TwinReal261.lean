import TrioDeep261

/-! Two like-stability nodes without any other zero force
three simple angular roots. Each eigendirection can be tested
on the remaining transverse nullcline. -/
open Set
noncomputable section
namespace Chambers.Twin

theorem cubic_descent {a b c d x y : ℝ} (ha : 0 < a) (hxy : x < y)
    (hx : 0 < Binary.cubic a b c d x 1) (hy : Binary.cubic a b c d y 1 < 0) :
    0 < Binary.delta a b c d := by
  let f := fun s => Binary.cubic a b c d s 1
  have hc : Continuous f := by unfold f Binary.cubic; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hxy.le hc.continuousOn ⟨hy.le,hx.le⟩
  have h₁ : x < r := hr.1.lt_of_ne fun h => hx.ne' (h.symm ▸ he)
  have h₂ : r < y := hr.2.lt_of_ne fun h => hy.ne (h ▸ he)
  let u := b+a*r
  let v := c+u*r
  let Q := fun z => a*z^2+u*z+v
  have hD : d = -v*r := by unfold v u; unfold f Binary.cubic at he; linarith only [he]
  have hq (s : ℝ) : Binary.cubic a b c d s 1 = (s-r)*Q s := by
    rw [hD]; unfold Binary.cubic Q v u; ring
  rw [hq] at hx hy
  have hx' := neg_of_mul_pos_right hx (sub_neg.mpr h₁).le
  have hy' := neg_of_mul_neg_right hy (sub_pos.mpr h₂).le
  have hr' : Q r < 0 := by
    have he := mul_neg_of_pos_of_neg (sub_pos.mpr h₂) hx'
    have hg := mul_neg_of_pos_of_neg (sub_pos.mpr h₁) hy'
    have hh := mul_pos (mul_pos (mul_pos ha (sub_pos.mpr hxy)) (sub_pos.mpr h₁)) (sub_pos.mpr h₂)
    apply neg_of_mul_neg_right _ (sub_pos.mpr hxy).le
    unfold Q at he hg ⊢; linarith only [he,hg,hh]
  have hd : 0 < u^2-4*a*v := by
    have he := mul_neg_of_pos_of_neg ha hr'
    unfold Q at he; linarith only [he,sq_nonneg (2*a*r+u)]
  have he : Binary.delta a b c d = (u^2-4*a*v)*(Q r)^2 := by
    rw [hD]; unfold Binary.delta Q v u; ring
  rw [he]; exact mul_pos hd (sq_pos_of_ne_zero hr'.ne)

namespace Pair
variable (a : Pair) {i e z y : ℝ}
def G (z : ℝ) := Binary.cubic a.v a.β (a.c+a.g) (-a.g*a.μ) z 1
def Without (e : ℝ) := (e+a.B*a.ρ)^2+4*a.cross*a.A < 0
def Nodes (e : ℝ) := ∀ i : ℝ, i^2 = 1 → 0 < e+a.β*i ∧ 8*a.g*a.v*i*(i-a.ρ) ≤ (e+a.β*i)^2
def Leading (e : ℝ) := a.Good ∧ a.Without e ∧ a.Nodes e

theorem negative_cross (h : a.Good) (hw : a.Without e) : a.cross < 0 := by
  unfold Without at hw
  exact neg_of_mul_neg_left (by linarith only [hw,sq_nonneg (e+a.B*a.ρ)]) (a.A_pos h).le

theorem no_mark (h : a.Good) (hw : a.Without e) (y : ℝ) : (vel (a.form e) (a.point y)).2 < 0 := by
  rw [a.pt_motion]
  have hc := a.negative_cross h hw
  apply neg_of_mul_pos_right _ hc.le
  unfold Without at hw
  linarith only [hw,sq_nonneg (2*a.cross*y+e+a.B*a.ρ)]

theorem eigen (h : a.Good) (hn : a.Nodes e) (hi : i^2 = 1) :
    ∃ z, i*z < 0 ∧ 2*i*a.v*z^2+(e+a.β*i)*z+a.g*(i-a.ρ) = 0 := by
  obtain ⟨ht,hd⟩ := hn _ hi
  have hv := h.2.1
  have hne : i ≠ 0 := fun he => by simp [he] at hi
  let D := Real.sqrt ((e+a.β*i)^2-8*a.g*a.v*i*(i-a.ρ))
  have he : D^2 = (e+a.β*i)^2-8*a.g*a.v*i*(i-a.ρ) := Real.sq_sqrt (sub_nonneg.mpr hd)
  let z := (-(e+a.β*i)-D)/(4*i*a.v)
  have hval : z*(4*i*a.v) = -(e+a.β*i)-D := div_mul_cancel₀ _ (by positivity)
  refine ⟨z,neg_of_mul_neg_left (by linarith only [hval,ht,show 0 ≤ D from Real.sqrt_nonneg _]) hv.le,?_⟩
  unfold z
  field_simp
  linarith only [he]

theorem test (h : a.Good) (hw : a.Without e) (hi : i^2 = 1) (hz : z ≠ 0)
    (ht : 2*i*a.v*z^2+(e+a.β*i)*z+a.g*(i-a.ρ) = 0) : z*a.G z < 0 := by
  rcases eq_or_ne z a.μ with rfl|hn
  · rw [show a.μ*a.G a.μ = a.μ^2*a.cross by unfold G Binary.cubic cross; ring]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hz) (a.negative_cross h hw)
  let y := (a.ρ-i)/(z-a.μ)
  have he : a.ρ+a.μ*y = i+z*y := by
    have hh : y*(z-a.μ) = a.ρ-i := div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
    linarith only [hh]
  have hx : z*(vel (a.form e) (a.point y)).2 = y^2*a.G z := by
    rw [a.motion]
    simp only [point,he]
    unfold G Binary.cubic
    linear_combination y*ht+z*a.v*hi+a.g*y*he
  have hy := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hz) (a.no_mark h hw y)
  have ht' : y^2*(z*a.G z) < 0 := by rw [mul_left_comm,←hx]; linarith only [hy]
  exact neg_of_mul_neg_right ht' (sq_nonneg _)

theorem delta_pos (h : a.Leading e) : 0 < delta (a.form e) := by
  obtain ⟨x,hx,hx'⟩ := a.eigen h.1 h.2.2 (i:=1) (by norm_num)
  obtain ⟨y,hy,hy'⟩ := a.eigen h.1 h.2.2 (i:=-1) (by norm_num)
  have h₁ : x < 0 := by linarith only [hx]
  have h₂ : 0 < y := by linarith only [hy]
  have hu := a.test h.1 h.2.1 (i:=1) (by norm_num) h₁.ne hx'
  have hv := a.test h.1 h.2.1 (i:=-1) (by norm_num) h₂.ne' hy'
  have hw := cubic_descent h.1.2.1 (h₁.trans h₂) (pos_of_mul_neg_right hu h₁.le)
    (neg_of_mul_neg_right hv h₂.le)
  simpa [delta,form] using hw

theorem zero_axis (h : a.Good) (hw : a.Without e) {p : Plane} (hp : vel (a.form e) p = 0) :
    p.2 = 0 := by
  by_contra he
  have hh : p = a.point p.2 := Prod.ext (a.other h hp he).1 rfl
  rw [hh] at hp
  exact (a.no_mark h hw p.2).ne (congrArg Prod.snd hp)

theorem leading_mem (h : a.Leading e) : a.form e ∈ U := by
  have hn : Nonfocal (a.form e) := by
    rintro ⟨x,y⟩ hp
    have he := a.zero_axis h.1 h.2.1 hp; change y = 0 at he; subst y
    rw [a.index,a.rate]; linarith only [(h.2.2 x (a.axis h.1 hp rfl)).2]
  refine hn.regular (infinity_regular ?_ (a.delta_pos h).ne') ?_
  · apply (leading_polynomial _).2
    left; rw [a.resultant]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.1.1.ne') h.1.2.1.ne') (a.negative_cross h.1 h.2.1).ne
  rintro ⟨x,y⟩ hp
  have he := a.zero_axis h.1 h.2.1 hp; change y = 0 at he; subst y
  exact (a.regular_axis h.1 (a.axis h.1 hp rfl)).ne'

end Pair
end Chambers.Twin

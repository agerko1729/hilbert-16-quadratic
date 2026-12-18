import RailShift261
import ChartQuartic261

/-! Coordinates with two sources on the horizontal axis.
The leading field along the secant points vertically upwards. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin
open Chambers.Affine Wheel

structure Pair where
  g : ℝ
  v : ℝ
  ρ : ℝ
  μ : ℝ
  β : ℝ
  c : ℝ

namespace Pair
variable (a : Pair) {i e t : ℝ} {p : Plane}
def form (e : ℝ) : Coeff := ![0,0,a.g*a.ρ,0,-a.g,a.g*a.μ,-a.v,0,e,a.v,a.β,a.c]
def Good := 0 < a.g ∧ 0 < a.v ∧ a.ρ^2 < 1
def cross := a.v*a.μ^2+a.β*a.μ+a.c

theorem motion (e : ℝ) (p : Plane) : vel (a.form e) p =
    (-a.g*p.2*(p.1-a.ρ-a.μ*p.2),a.v*(p.1^2-1)+a.β*p.1*p.2+a.c*p.2^2+e*p.2) := by
  ext <;> simp [vel,hom,form] <;> ring

theorem cont : Continuous a.form := by
  apply continuous_pi; intro i; fin_cases i <;> simp [form] <;> fun_prop

theorem index (i e : ℝ) : det (a.form e) (i,0) = 2*a.g*a.v*i*(i-a.ρ) := by
  simp [form,det]; ring
theorem rate (i e : ℝ) : tr (a.form e) (i,0) = e + a.β*i := by simp [form,tr]
theorem hand (i e : ℝ) : Network.sense (a.form e) (i,0) = 2*a.v*i := by
  simp [Network.sense,form,jac]
theorem root (hi : i^2 = 1) : vel (a.form e) (i,0) = 0 := by simp [a.motion,hi]

theorem width (h : a.Good) (hi : i^2 = 1) : 0 < 1-i*a.ρ := by
  have ht : (i*a.ρ)^2 < 1 := by rw [mul_pow,hi,one_mul]; exact h.2.2
  nlinarith only [ht,sq_nonneg (1-i*a.ρ)]

theorem regular_axis (h : a.Good) (hi : i^2 = 1) : 0 < det (a.form e) (i,0) := by
  rw [a.index,show 2*a.g*a.v*i*(i-a.ρ) = 2*a.g*a.v*(1-i*a.ρ) by linear_combination 2*a.g*a.v*hi]
  exact mul_pos (mul_pos (mul_pos (by norm_num) h.1) h.2.1) (a.width h hi)

theorem source (he : |a.β| < e) (hi : i^2 = 1) : 0 < tr (a.form e) (i,0) := by
  rw [a.rate]
  rcases sq_eq_one_iff.mp hi with rfl|rfl <;> linarith only [he,le_abs_self a.β,neg_le_abs a.β]

theorem axis (h : a.Good) (hv : vel (a.form e) p = 0) (hp : p.2 = 0) :
    p.1^2 = 1 := by
  have he := congrArg Prod.snd hv
  simp [a.motion,hp,h.2.1.ne'] at he
  linarith only [he]

theorem other (h : a.Good) (hv : vel (a.form e) p = 0) (hp : p.2 ≠ 0) :
    p.1 = a.ρ+a.μ*p.2 ∧ det (a.form e) p = -a.g*(a.v*(1-a.ρ^2)+a.cross*p.2^2) := by
  have he := congrArg Prod.fst hv
  have hk := congrArg Prod.snd hv
  simp [a.motion,hp,h.1.ne'] at he
  have hx : p.1 = a.ρ+a.μ*p.2 := by linarith only [he]
  refine ⟨hx,?_⟩
  simp [a.motion,hx] at hk
  simp [det,form,cross,hx]
  linear_combination -a.g*hk

theorem saddle (h : a.Good) (hc : 0 < a.cross) (hv : vel (a.form e) p = 0) (hp : p.2 ≠ 0) :
    det (a.form e) p < 0 := by
  rw [(a.other h hv hp).2]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos h.1) (add_pos_of_pos_of_nonneg
    (mul_pos h.2.1 (sub_pos.mpr h.2.2)) (mul_nonneg hc.le (sq_nonneg _)))

def reflect (i : ℝ) : Matrix2 := ((i,0),(0,1))
def atMark (i e : ℝ) := change (reflect i) (-1,0) (a.form e)
theorem direct (i : ℝ) : determinant (reflect i) = i := by simp [determinant,wedge,reflect]
theorem frame (hi : i^2 = 1) (e : ℝ) : Pushes (reflect i) (-1,0) (a.form e) (a.atMark i e) := by
  apply change_spec
  rw [direct]
  exact fun hz => by simp [hz] at hi

theorem aligned (h : a.Good) (hi : i^2 = 1) (e : ℝ) :
    0 < determinant (reflect i) * Network.sense (a.form e) (i,0) := by
  rw [direct,a.hand,show i*(2*a.v*i) = 2*a.v by linear_combination 2*a.v*hi]
  exact mul_pos (by norm_num) h.2.1

theorem base (hi : i^2 = 1) : act (reflect i) (i,0)+(-1,0) = (0:Plane) := by
  ext <;> simp [act,reflect,←pow_two,hi]

theorem spec (hi : i^2 = 1) (e : ℝ) (p : Plane) :
    vel (a.atMark i e) p = (-a.g*p.2*(p.1+(1-i*a.ρ)-i*a.μ*p.2),
      a.v*((p.1+1)^2-1)+a.β*i*(p.1+1)*p.2+a.c*p.2^2+e*p.2) := by
  have he := (a.frame hi e).forward (i*(p.1+1),p.2)
  have ht : act (reflect i) (i*(p.1+1),p.2)+(-1,0) = p := by
    ext <;> simp [act,reflect,←mul_assoc,←pow_two,hi]
  rw [ht,a.motion] at he
  rw [he]
  rcases sq_eq_one_iff.mp hi with rfl|rfl <;> ext <;> simp only [act,reflect] <;> ring

theorem good_axis (h : a.Good) (hi : i^2 = 1) (e : ℝ)
    (p : Plane) (hv : vel (a.atMark i e) p = 0) (hy : p.2 = 0) : 0 ≤ det (a.atMark i e) p := by
  have he := a.frame hi e
  obtain ⟨q,rfl⟩ := surj_frame he p
  rw [(he.eigenvalues q).2]
  simp [act,reflect] at hy
  have hu := (frame_zeros he q).1 hv
  rcases q with ⟨x,y⟩; change y = 0 at hy; subst y
  exact (a.regular_axis h (a.axis h hu rfl)).le

def rail (h : a.Good) (hm : a.μ ≠ 0) (hi : i^2 = 1) (e : ℝ) : Rail (a.atMark i e) where
  m := i*a.μ
  b := 1-i*a.ρ
  c := a.g
  skew := mul_ne_zero (by intro he; simp [he] at hi) hm
  width := a.width h hi
  scale := h.1
  field p := congrArg Prod.fst (a.spec hi e p)
  knots p hv hd := by
    have hp : p.2 ≠ 0 := fun hy => hd.not_ge (a.good_axis h hi e p hv hy)
    have he := congrArg Prod.fst hv
    rw [a.spec hi e] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (neg_ne_zero.mpr h.1.ne') hp)

end Pair
end Chambers.Twin

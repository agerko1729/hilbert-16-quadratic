import FenceSpin261
open Set
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Chambers.Offset (Raw)
variable {r : Data} {p : Raw} {m v : Plane} {x y t : ℝ}

def curl (p : Raw) (m : Plane) (t : ℝ) :=
  m.2*t^2 + ((1-2*p.q)*m.1-p.B*m.2-p.d)*t - (p.B*m.1+2*p.C*m.2+p.e)
def lead (p : Raw) (t : ℝ) := (1-p.q)*t^2-p.B*t-p.C
def tilt (p : Raw) (m : Plane) (t : ℝ) :=
  -p.q*m.2*t^3+(p.q*m.1+p.d)*t^2+(p.C*m.2+p.e)*t-m.1*p.C

structure Spin (r : Data) (m : Plane) : Prop where
  west : m.1 < 0
  high : 0 < m.2
  zero : vel r.p.make m = 0
  rot : ∀ t, 2 < curl r.p m t
  reach : r.b*m.2+r.l-m.1 ≤ 10
  deep : ∀ t, -1/10 ≤ lead r.p t
  right : ∀ t, lead r.p t < 0 → r.b+1 ≤ t
  neg : ∀ t, 0 < t → tilt r.p m t < 0

namespace Spin
variable (h : Spin r m)
include h
theorem rota (v : Plane) (hv : v ≠ 0) : 0 < wedge v (act (jac r.p.make m) v) := by
  rcases eq_or_ne v.2 0 with ht|ht
  · have hx : v.1 ≠ 0 := fun he => hv (Prod.ext he ht)
    have hr : wedge v (act (jac r.p.make m) v) = m.2*v.1^2 := by
      simp [wedge,act,jac,Raw.make,ht]; ring
    rw [hr]
    exact mul_pos h.high (sq_pos_of_ne_zero hx)
  have he : wedge v (act (jac r.p.make m) v) = v.2^2 * curl r.p m (v.1/v.2) := by
    simp [wedge,act,jac,Raw.make,curl]; field_simp; ring
  rw [he]
  exact mul_pos (sq_pos_of_ne_zero ht) ((by norm_num : (0:ℝ)<2).trans (h.rot _))

theorem upper (hy : 0 < y) (hl : lateral r m (y*t,y)) :
    0 < curl r.p m t + y*lead r.p t := by
  have ha := h.rot t
  rcases le_or_gt 0 (lead r.p t) with hg|hg
  · linarith [mul_nonneg hy.le hg]
  have hu : y ≤ 10 := by
    unfold lateral at hl
    linarith only [hl,h.reach,mul_le_mul_of_nonneg_left (h.right t hg) hy.le]
  linarith only [ha,hu,mul_le_mul_of_nonneg_left (h.deep t) hy.le]

theorem stop (v : Plane) (hv : v ≠ 0) (hp : 0 < m.2+v.2) (hl : lateral r m v)
    (a : ℝ) (ha : vel r.p.make (m+v) = a • v) : a < 0 := by
  have h₁ := congrArg Prod.fst h.zero
  have h₂ := congrArg Prod.snd h.zero
  simp [vel,hom,Raw.make] at h₁ h₂
  have hn : v.2 ≠ 0 := by
    intro ht
    have he := congrArg Prod.snd ha
    simp [vel,hom,Raw.make,ht] at he
    have hh : m.2 * v.1 = 0 := by linarith only [he,h₂]
    exact hv (Prod.ext ((mul_eq_zero.mp hh).resolve_left h.high.ne') ht)
  let y := v.2
  let t := v.1/v.2
  have he : v = (y*t,y) := by ext <;> simp [t,y,hn,mul_div_cancel₀]
  have hh : lateral r m (y*t,y) := he ▸ hl
  rw [he] at ha
  have hx := congrArg Prod.fst ha
  have hy := congrArg Prod.snd ha
  simp [vel,hom,Raw.make] at hx hy
  let T := r.p.q*t^2+r.p.B*t+r.p.C
  let L := (2*r.p.q*m.1+r.p.B*m.2+r.p.d)*t+r.p.B*m.1+2*r.p.C*m.2+r.p.e
  have h₃ : L+y*T = a*t := by
    apply mul_left_cancel₀ (show y ≠ 0 from hn)
    unfold L T
    linear_combination hx-h₁
  have h₄ : (m.2+y)*t+m.1 = a := by
    apply mul_left_cancel₀ (show y ≠ 0 from hn)
    linear_combination hy-h₂
  have h₅ : curl r.p m t+y*lead r.p t = 0 := by
    unfold L T at h₃
    unfold curl lead; linear_combination t*h₄-h₃
  have h₆ : y < 0 := lt_of_le_of_ne (le_of_not_gt fun hy' => (h.upper hy' hh).ne' h₅) hn
  have hd : 0 < lead r.p t := by
    have hneg : y*lead r.p t < 0 := by linarith only [h₅,h.rot t]
    exact pos_of_mul_neg_right hneg h₆.le
  by_contra! hu
  have ht : 0 < t := by
    apply pos_of_mul_pos_right _ hp.le
    change 0 < (m.2+y)*t
    linarith only [hu,h₄,h.west]
  have hv : tilt r.p m t = a*lead r.p t := by
    unfold tilt lead
    unfold L T at h₃
    linear_combination t*h₃-(r.p.q*t^2+r.p.B*t+r.p.C)*h₄
  exact (h.neg t ht).not_ge (hv.symm ▸ mul_nonneg hu hd.le)

end Spin
end Chambers.Fence

import ReciprocalQuartic261
import TwinTilt261
import ChartTest261

/-! Coordinates for a quadratic field with just two finite sources.
The quartic has roots -A, B and a conjugate pair with real part W
and squared imaginary part h. The output shear is measured from
the zero trace at the first root. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair

structure Data where
  k : ℝ
  A : ℝ
  B : ℝ
  W : ℝ
  h : ℝ
  d : ℝ

namespace Data
variable (a : Data)
def m := a.A*((a.k+1)*a.A+a.k*(a.B+2*a.W))+a.d
def H := a.W^2+a.h
def S (x : ℝ) := (x-a.W)^2+a.h
def P := a.k*(a.H-2*a.W*(a.A-a.B)-a.A*a.B)+a.m
def Q := a.k*(a.A-a.B-2*a.W)
def E := -a.k*((a.A-a.B)*a.H+2*a.A*a.B*a.W)
def C := -a.k*a.A*a.B*a.H
def F := rect a.P a.Q a.E a.k a.m a.C 1
def L := pt 1 (-a.A)
def R := pt 1 a.B
def D := (a.A+a.B)*((a.k+1)*(a.B-a.A)-2*a.k*a.W)-a.d
def gamma := a.k*a.A+(a.k-1)*a.B

structure Good : Prop where
  k : 1 < a.k
  A : 0 < a.A
  B : 0 < a.B
  h : 0 < a.h
  d : 0 < a.d
  D : 0 < a.D

theorem id3 : a.F 3 = a.k := rfl
theorem id5 : a.F 5 = a.C := rfl
theorem id6 : a.F 6 = 1 := rfl
theorem rectangular : Rect a.F := by simp [F,rect,Rect]
theorem poly (x : ℝ) : quartic a.F x = a.k*(x+a.A)*(x-a.B)*a.S x := by
  unfold F;rw [rect_q];unfold P Q E C H S;ring

theorem valid (h : a.Good) : Form a.F := by
  rw [F,rect_form]
  refine .inr ⟨h.k,?_⟩
  have := h.A;have := h.B;have := h.h;have := zero_lt_one.trans h.k
  rw [C,show -a.k*a.A*a.B*a.H = -(a.k*a.A*a.B*a.H) by ring,neg_lt_zero]
  unfold H;positivity

theorem all (h : a.Good) {q : Plane} (hq : vel a.F q = 0) : q = a.L ∨ q = a.R := by
  obtain ⟨hn,he⟩ := a.rectangular.point hq (by rw [id6];norm_num)
  have ht := (a.rectangular.root hn).mp (he ▸ hq)
  rw [poly] at ht
  have hh : 0 < a.S q.1 := add_pos_of_nonneg_of_pos (sq_nonneg _) h.h
  rcases mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hh.ne') with ht|ht
  · have hv := (mul_eq_zero.mp ht).resolve_left (zero_lt_one.trans h.k).ne'
    left; rw [show q.1 = -a.A by linarith only [hv]] at he
    exact he
  right;rw [sub_eq_zero.mp ht] at he;exact he

theorem left (h : a.Good) : vel a.F a.L = 0 :=
  (a.rectangular.root (neg_ne_zero.mpr h.A.ne')).mpr (by simp [a.poly])
theorem right (h : a.Good) : vel a.F a.R = 0 :=
  (a.rectangular.root h.B.ne').mpr (by simp [a.poly])
theorem trL (h : a.Good) : tr a.F a.L = a.d/a.A := by
  unfold F;rw [rect_tr];unfold L pt Q m;dsimp only
  have := h.A.ne';field_simp;ring
theorem trR (h : a.Good) : tr a.F a.R = a.D/a.B := by
  unfold F;rw [rect_tr];unfold R pt Q m D;dsimp only
  have := h.B.ne';field_simp;ring
theorem detL (h : a.Good) : det a.F a.L = a.k*(a.A+a.B)*a.S (-a.A)/a.A := by
  unfold F;rw [rect_det];unfold L pt Q E C H S;dsimp only
  have := h.A.ne';field_simp;ring
theorem detR (h : a.Good) : det a.F a.R = a.k*(a.A+a.B)*a.S a.B/a.B := by
  unfold F;rw [rect_det];unfold R pt Q E C H S;dsimp only
  have := h.B.ne';field_simp;ring

theorem ytL (h : a.Good) : 0 < a.L.2 := by simp [L,pt,h.A]
theorem ytR (h : a.Good) : a.R.2 < 0 := div_neg_of_neg_of_pos (by norm_num) h.B

theorem branch (h : a.Good) {p : Plane} (hp : vel a.F p = 0) :
    0 < det a.F p ∧ 0 < tr a.F p := by
  have := h.A;have := h.B;have := h.h;have := zero_lt_one.trans h.k
  rcases a.all h hp with rfl|rfl
  · rw [a.detL h,a.trL h]
    exact ⟨by unfold S;positivity,div_pos h.d h.A⟩
  rw [a.detR h,a.trR h]
  exact ⟨by unfold S;positivity,div_pos h.D h.B⟩

theorem affine (h : a.Good) : ¬badFinite a.F := by
  rintro ⟨p,hp,hd|⟨_,hd⟩⟩
  · exact (a.branch h hp).1.ne' hd
  exact (a.branch h hp).2.ne' hd

theorem upper (h : a.Good) (hw : 0 ≤ a.W)
    (ht : (2*a.k+1)*a.H ≤ ((a.k+1)*a.A+a.k*(a.B+2*a.W))*(a.A+2*a.W)) :
    Gain.Certificate a.F 1 := by
  have hc : Gain.Certificate a.F (1/a.F 6) := by
    refine Gain.from_quartic (i:=1) (e:=2*a.W) (v:=a.H) a.rectangular h.k
      (by rw [id6];norm_num) (by norm_num) h.A h.B (by positivity) ?_ ?_ ?_ ht
    · simpa [L,id6] using (a.branch h (a.left h)).2
    · intro x;rw [a.poly,id3];unfold S H;ring
    intro x _;unfold H;linarith only [sq_nonneg (x+a.W),h.h]
  simpa [id6] using hc

end Data
end Chambers.Chart.Pair

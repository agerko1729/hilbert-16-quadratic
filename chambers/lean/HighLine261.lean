import HighCut261

/-! The real line determined by the complex pair is a one-way
cut. On the positive ordinate side it bounds the reciprocal
horizontal velocity. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair.Data
open Chambers.Affine Wheel
variable (a : Data)

def sec := Wheel.side 1 (-a.H) (-2*a.W)
def margin := a.m+(a.k-1)*a.H-a.k*a.A*a.B

theorem sec_motion (p : Space) (he : a.sec p = 0) :
    a.sec (compact a.F p) = a.margin*((p.2+a.W*p.1.2)^2+a.h*p.1.2^2) := by
  unfold sec Wheel.side at he ⊢
  have hh : p.1.1 = a.H*p.1.2+2*a.W*p.2 := by linarith only [he]
  unfold compact hom;dsimp only
  rw [hh]
  simp [F,rect,P,E,C,Q,H,margin];ring

theorem margin_pos (h : a.Good) (ht : -a.A ≤ a.W) : 0 < a.margin := by
  have ha : 0 ≤ a.A+a.W := by linarith only [ht]
  have he := mul_nonneg (sub_nonneg.mpr h.k.le) ha
  have hb : 0 ≤ (a.k+1)*a.A+(a.k-1)*a.W := by linarith only [he,h.A]
  unfold margin m H
  linarith only [h.d,mul_nonneg ha hb,mul_nonneg (sub_nonneg.mpr h.k.le) h.h.le]

theorem sec_L (h : a.Good) : a.sec (a.L,1) < 0 := by
  apply neg_of_mul_neg_left _ h.A.le
  have he : a.sec (a.L,1)*a.A = -a.S (-a.A) := by
    unfold sec Wheel.side L pt S H;dsimp only
    have := h.A.ne';field_simp;ring
  rw [he];unfold S
  linarith only [h.h,sq_nonneg (-a.A-a.W)]

theorem upper_motion (h : a.Good) (ht : -a.A ≤ a.W)
    {K : Set Plane} {S₀ : Set Space} (Hc : Candidate a.F a.L K S₀) :
    ∀ q ∈ S₀, 0 < q.1.2 ∧ Gain.X a.F q ≤ a.S (-Gain.Z q) := by
  have hu (q : Space) (hq : q ∈ S₀) : 0 < q.1.2 :=
    pos_of_mul_pos_right (Hc.same a.rectangular h.k (by rw [id6];norm_num) _ hq) (a.ytL h).le
  have hv (q : Space) (hq : q ∈ S₀) (he : a.sec q = 0) : 0 < a.sec (compact a.F q) := by
    rw [a.sec_motion _ he]
    exact mul_pos (a.margin_pos h ht)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.h (sq_pos_of_pos (hu _ hq))))
  have he := Hc.cross (a:=1) one_ne_zero hv
  intro q hq
  have hz : a.sec q < 0 := neg_of_mul_pos_right (he _ hq) (a.sec_L h).le
  have hy := hu _ hq
  refine ⟨hy,?_⟩
  have hw : (Gain.X a.F q-a.S (-Gain.Z q))*q.1.2 = a.sec q := by
    unfold Gain.X Gain.Z sec Wheel.side S H;rw [id6]
    field_simp;ring
  exact (sub_neg.mp (neg_of_mul_neg_left (hw.symm ▸ hz) hy.le)).le

end Chambers.Chart.Pair.Data

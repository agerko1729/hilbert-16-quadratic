import SkiesMiddleLift261

/-! Signed gaps express both saddle tests, the saddle trace
and the first coefficient in the same four shape parameters. -/
open Set
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
def a (w : Data) := w.A-w.C
def b (w : Data) := w.B-w.C
def u (w : Data) := w.C+w.v
def H (w : Data) := split w-w.C
def J (w : Data) := 1/b w-(w.k-1)/w.C-1/u w
def L (w : Data) := H w*(J w+1/a w)-1
def Weak (w : Data) := tr w.f w.q=0
variable {w z : Data} (h : w.Roots)
include h
theorem posA : 0<a w := sub_pos.mpr (h.hB.trans h.hA)
theorem posB : 0<b w := sub_pos.mpr h.hB
theorem posU : 0<u w := add_pos h.hC h.v
theorem b_lt : b w<a w := sub_lt_sub_right h.hA _
theorem H_val : rise w*H w=w.k*(a w+b w-u w)-2*w.C := by
  have he := split_id h
  unfold H a b u rise Data.D at *
  linarith only [he]
theorem H_lt : H w<a w := sub_lt_sub_right (split_bound h).2 _
theorem H_ge : -u w<H w := by unfold u H;linarith only [(split_bound h).1]
theorem coeff : ell w=w.C*span w*L w := by
  have hh : span w=u w*a w*b w := rfl
  have he : balance w=(w.k-1)*span w+w.C*(a w*b w-u w*(a w+b w)) := by unfold balance a b u;ring
  rw [ell,he,hh,L,J,H]
  field_simp [(posA h).ne',(posB h).ne',(posU h).ne',h.hC.ne'];ring
theorem at_seat : w.B*tr w.f w.s=w.U₁ w.B := by
  rw [h.trace,w.seat]
  unfold Data.D Data.m Data.U₁ Data.N
  field_simp [(h.hC.trans h.hB).ne'];ring
theorem chase : w.B*tr w.f w.s=w.C*tr w.f w.q+rise w*b w*(H w-b w) := by
  rw [h.tq,at_seat h]
  have he := H_val h
  unfold rise Data.U₁ Data.N a b u at *
  linear_combination -(w.B-w.C)*he
theorem low_val : (lo w).δ=w.C*tr w.f w.q+w.C*b w*u w*J w := by
  rw [h.tq,J]
  field_simp [(posB h).ne',(posU h).ne',h.hC.ne']
  unfold Mast.δ lo Data.m Data.U₁ Data.N b u
  ring
theorem gapJ : 0<test w ↔ (w.k-1)/w.C<1/b w := by
  rw [div_lt_div_iff₀ h.hC (posB h)]
  unfold b test;constructor <;> intro he <;> linarith only [he]
theorem posJ (hj : 0<J w) : 0<test w ∧ b w<u w := by
  have he := div_pos (sub_pos.mpr h.k) h.hC
  unfold J at hj
  refine ⟨(gapJ h).mpr (by linarith only [hj,one_div_pos.mpr (posU h)]),?_⟩
  by_contra! hh
  linarith only [hj,he,one_div_le_one_div_of_le (posU h) hh]

theorem neg_left (hs : 0<test w) (ht : H w≤0) : L w<0 := by
  have hb := (gapJ h).mp hs
  have hu : -(1/u w)≤J w+1/a w := by unfold J;linarith only [hb,one_div_pos.mpr (posA h)]
  have hr := mul_le_mul_of_nonpos_left hu ht
  have hk := mul_lt_mul_of_pos_right (H_ge h) (one_div_pos.mpr (posU h))
  rw [neg_mul,mul_one_div_cancel (posU h).ne'] at hk
  unfold L;linarith only [hr,hk]

theorem neg_middle (hs : H w≤b w) (ht : 0<H w) : L w<0 := by
  have hk := div_pos (sub_pos.mpr h.k) h.hC
  have hy := one_div_pos.mpr (posB h)
  by_cases hv : u w≤a w
  · have hu : J w+1/a w<1/b w := by unfold J;linarith only [one_div_le_one_div_of_le (posU h) hv,hk]
    have hr := mul_lt_mul_of_pos_left hu ht
    have hh := mul_le_mul_of_nonneg_right hs hy.le
    rw [mul_one_div_cancel (posB h).ne'] at hh
    unfold L;linarith only [hr,hh]
  have ha : 2*H w<b w := by
    apply lt_of_mul_lt_mul_left _ h.posK.le
    have hh := H_val h
    unfold rise at hh
    linarith only [hh,ht,h.hC,mul_lt_mul_of_pos_left (not_le.mp hv) h.posK]
  have hu : J w+1/a w<2*(1/b w) := by
    unfold J;linarith only [hk,one_div_pos.mpr (posU h),one_div_le_one_div_of_le (posB h) (b_lt h).le]
  have hr := mul_lt_mul_of_pos_left hu ht
  have hh := mul_lt_mul_of_pos_right ha hy
  rw [mul_one_div_cancel (posB h).ne'] at hh
  unfold L;linarith only [hr,hh]

theorem neg_below (hs : 0<test w) (hb : H w≤b w) : L w<0 :=
  (le_or_gt (H w) 0).elim (neg_left h hs) (neg_middle h hb)
theorem neg_higher (ht : 0<H w) (hv : J w≤0) : L w<0 := by
  have hr := mul_nonpos_of_nonneg_of_nonpos ht.le hv
  have hh := mul_lt_mul_of_pos_right (H_lt h) (one_div_pos.mpr (posA h))
  rw [mul_one_div_cancel (posA h).ne'] at hh
  unfold L;linarith only [hr,hh]
theorem higher (hs : 0<test w) (hv : 0≤L w) : b w<H w ∧ 0<J w := by
  have ha := lt_of_not_ge (fun he=>hv.not_gt (neg_below h hs he))
  exact ⟨ha,lt_of_not_ge fun hg=>hv.not_gt (neg_higher h ((posB h).trans ha) hg)⟩
end Chambers.Skies.Median
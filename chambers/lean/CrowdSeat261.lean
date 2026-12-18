import CrowdDial261

/-! The scalar stopping rules on the lone-weak sheet.
When the opposite trace cannot reach zero by adjusting
the lone root alone, adjust the quadratic coefficient. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Dual.Tied (wall)
variable {w : Binest.Data} {q d : ℝ}
def closer (w : Binest.Data) (d : ℝ) := {w with B:=d}
def destB (w : Binest.Data) := w.A-w.q*(w.X-w.Y)/(1+w.q)
def destQ (w : Binest.Data) := (w.A-w.B)/weight w
def seat (w : Binest.Data) : TraceWall.S := (C w,w.a,w.b)
def Seated (w : Binest.Data) := Both (w.chart w.right) w.a w.b
def Advance := ∀ (w : Binest.Data),Roots w → Seated w → 0<surplus w → ∀d∈Ioc 0 w.B,
  0<surplus (closer w d) → Seated (closer w d)

@[simp] theorem fixedB (w : Binest.Data) : closer w w.B=w := rfl
@[simp] theorem fixedQ (w : Binest.Data) : fresh w w.q=w := rfl

theorem seat_path {a b : ℝ} {L : ℝ→Binest.Data} (hab : a≤b)
    (h : ∀ s∈Icc a b, Seated (L s)) (hc : ContinuousOn (fun s=>seat (L s)) (Icc a b)) :
    JoinedIn wall (seat (L b)) (seat (L a)) := by
  have h' := ((convex_Icc (𝕜:=ℝ) a b).isPathConnected (nonempty_Icc.mpr hab)).joinedIn _ (right_mem_Icc.mpr hab)
    _ (left_mem_Icc.mpr hab)
  apply (h'.map hc).mono
  rintro _ ⟨z,hz,rfl⟩; exact (h z hz).point

namespace Roots
variable (h : Roots w)
include h
theorem closer (hd : 0<d) : Roots (Crowd.closer w d) := ⟨h.lo,h.hi,h.A,hd,h.ax,h.xy⟩
theorem zero (ho : Oval (w.chart w.right)) (hz : surplus w=0) : Tie (w.chart w.right) w.a w.b := by
  have he : Chambers.tr (C w) w.a=0 := by rw [h.tr,hz,mul_zero,zero_div]
  have hv : Chambers.tr (C w) w.b=0 := by rw [C,w.rateR h.B.ne',sub_self,zero_div]
  exact ⟨h.both ho le_rfl (.inl ((field_trace _ _).trans he)),he,hv⟩
theorem detuneB (d : ℝ) : surplus (Crowd.closer w d)=(1+w.q)*(d-destB w) := by
  unfold surplus freq destB Binest.Data.D Binest.Data.P Crowd.closer
  have hn := (add_pos zero_lt_one h.lo).ne'
  field_simp;ring
theorem detuneQ (q : ℝ) : surplus (Crowd.fresh w q)=weight w*(q-destQ w) := by
  rw [surplus_eq,mul_sub,destQ,mul_div_cancel₀ _ h.burden.ne']
  change q*weight w+w.B-w.A=_;ring
theorem freq_pos : 0<freq w := by
  have hv := h.right
  rw [flow] at hv
  exact pos_of_mul_pos_right hv h.B.le
theorem freq_le (hd : d≤w.B) : freq (Crowd.closer w d)≤freq w := by
  unfold freq Binest.Data.D Binest.Data.P Crowd.closer
  linarith only [mul_le_mul_of_nonneg_left hd (add_pos zero_lt_one h.lo).le]
theorem gap_iff : Oval (w.chart w.right) ↔ w.B*(freq w)^2+4*(1-w.q)*w.q*w.A*w.X*w.Y<0 := by
  have he : w.right^2+4*(1-w.q)*w.C=w.B*(w.B*(freq w)^2+4*(1-w.q)*w.q*w.A*w.X*w.Y) := by
    rw [flow];unfold Binest.Data.C;ring
  constructor
  · intro hg;exact neg_of_mul_neg_right (he ▸ (show w.right^2+4*(1-w.q)*w.C<0 from hg.gap)) h.B.le
  exact fun hg=>⟨h.lo,h.hi,he.trans_lt (mul_neg_of_pos_of_neg h.B hg),zero_lt_one⟩
theorem ovalB (ho : Oval (w.chart w.right)) (hd : d∈Ioc 0 w.B) :
    Oval ((Crowd.closer w d).chart (Crowd.closer w d).right) := by
  have hu := h.closer hd.1
  apply hu.gap_iff.mpr
  have hm := mul_le_mul hd.2 (pow_le_pow_left₀ hu.freq_pos.le (h.freq_le hd.2) 2) (sq_nonneg _) h.B.le
  exact (add_le_add_left hm _).trans_lt (h.gap_iff.mp ho)
theorem focalB (hf : Node.Focus (Affine.jac (C w) w.a)) (hd : d∈Ioc 0 w.B)
    (hv : 0≤surplus (Crowd.closer w d)) : Node.Focus (Affine.jac (C (Crowd.closer w d)) w.a) := by
  apply (h.closer hd.1).turned.mpr
  have hh := sub_le_sub_right (h.freq_le hd.2) (w.P*w.A)
  have hm := mul_le_mul (add_le_add_right hd.2 w.A) (pow_le_pow_left₀ hv hh 2) (sq_nonneg _) (add_pos h.A h.B).le
  exact hm.trans_lt (h.turned.mp hf)

theorem finishQ (hc : Seated w) (ht : 0<surplus w) (hb : w.B≤w.A/2) (hh : 2*w.B*(w.X-w.Y)≤w.A^2) :
    Access (seat w) := by
  let q := destQ w
  have hq : 0<q := div_pos (by linarith only [hb,h.A]) h.burden
  have he := h.detuneQ w.q
  rw [fixedQ] at he
  have hu : q≤w.q := (sub_pos.mp (pos_of_mul_pos_right (he ▸ ht) h.burden.le)).le
  have hv : w.B≤q*w.A := by
    unfold q destQ
    rw [div_mul_eq_mul_div,le_div_iff₀ h.burden]
    unfold weight;linarith only [hh,pow_le_pow_left₀ h.B.le hb 2,sq_nonneg w.A]
  let L := Crowd.fresh w
  have hL (s : ℝ) (hs : s∈Icc q w.q) : Seated (L s) := by
    apply h.coefficient hc ht (hq.trans_le hs.1) hs.2 (hv.trans (mul_le_mul_of_nonneg_right hs.1 h.A.le))
    rw [h.detuneQ]; exact mul_nonneg h.burden.le (sub_nonneg.mpr hs.1)
  have hk : Continuous (fun s=>seat (L s)) := by
    unfold seat C Binest.Data.F Binest.Data.chart Binest.Data.C Binest.Data.D Binest.Data.E Binest.Data.J
      Binest.Data.right Binest.Data.half Binest.Data.rise Binest.Data.fall Binest.Data.P
      Binest.Data.a Binest.Data.b L Crowd.fresh Offset.Raw.make
    dsimp only;fun_prop
  have hz : surplus (L q)=0 := by rw [h.detuneQ,sub_self,mul_zero]
  have ha := (h.fresh hq hu).zero (hL q (left_mem_Icc.mpr hu)).toOval hz
  have hj := seat_path hu hL hk.continuousOn
  rw [show L w.q=w from rfl] at hj
  exact ha.access.trans hj

end Roots
end Chambers.Fence.Crowd

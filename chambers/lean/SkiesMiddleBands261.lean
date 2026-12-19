import SkiesMiddleGaps261

/-! Two simple parts of the ordinary weak sheet. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
def lip (w : Data) := b w+u w+(b w+2*w.C)/w.k
def summit (w : Data) := lip w+rise w/(J w*w.k)
structure Sheet (w : Data) : Prop where
  h : w.Roots
  ht : Weak w
  hs : 0<test w
def Low (w : Data) := a w<lip w ∨ J w≤0
def High (w : Data) := 0<L w
variable {w z : Data}

theorem lip_id (h : w.Roots) : rise w*(H w-b w)=w.k*(a w-lip w) := by
  unfold lip
  have he := H_val h
  rw [mul_sub,mul_sub,mul_add,mul_div_cancel₀ _ h.posK.ne',he]
  unfold rise;ring
theorem lip_lt (h : w.Roots) : b w<lip w := by
  have hp := div_pos (add_pos (posB h) (mul_pos (by norm_num : (0:ℝ)<2) h.hC)) h.posK
  unfold lip;linarith only [hp,posU h]
theorem summit_high (h : w.Roots) (hj : 0<J w) (hs : summit w≤a w) : High w := by
  have hp := mul_pos hj h.posK
  have hs : rise w/(J w*w.k)≤a w-lip w := by unfold summit at hs;linarith only [hs]
  rw [div_le_iff₀ hp] at hs
  have hh : 1<J w*H w := by
    apply lt_of_mul_lt_mul_left _ (rise_pos h).le
    linarith only [hs,congrArg (J w * ·) (lip_id h),mul_pos (mul_pos (rise_pos h) hj) (posB h)]
  have ht := pos_of_mul_pos_right (zero_lt_one.trans hh) hj.le
  unfold High L
  linarith only [hh,mul_pos ht (one_div_pos.mpr (posA h))]

structure Common (w z : Data) : Prop where
  k : w.k=z.k
  C : w.C=z.C
  B : w.B=z.B
  v : w.v=z.v
theorem Common.uniform (h : Common w z) :
    b w=b z ∧ u w=u z ∧ test w=test z ∧ J w=J z ∧ lip w=lip z ∧ summit w=summit z := by
  simp only [b,u,test,J,lip,summit,rise,h.C,h.B,h.k,h.v,and_self]
theorem Common.grows (hc : Common w z) (h : w.Roots) (g : z.Roots) (hj : 0<J w)
    (ha : a w≤a z) : L w≤L z := by
  have hu := (posJ h hj).2
  let d := w.k*(u w-b w)+2*w.C
  have hd : 0<d := add_pos (mul_pos h.posK (sub_pos.mpr hu)) (mul_pos (by norm_num) h.hC)
  have he (p : Data) (hp : p.Roots) (hd : Common p w) :
      rise w*(L p+1)=w.k*a p*J w-d*J w+w.k-d*(1/a p) := by
    have ht := H_val hp
    rw [hd.k,hd.C,hd.uniform.1,hd.uniform.2.1,show rise p=rise w by unfold rise;rw [hd.k]] at ht
    rw [L,sub_add_cancel,←mul_assoc,ht,hd.uniform.2.2.2.1]
    unfold d
    field_simp [(posA hp).ne'];ring
  have hp := he w h ⟨rfl,rfl,rfl,rfl⟩
  have hq := he z g ⟨hc.k.symm,hc.C.symm,hc.B.symm,hc.v.symm⟩
  apply le_of_mul_le_mul_left _ (rise_pos h)
  linarith only [hp,hq,mul_le_mul_of_nonneg_left ha (mul_pos h.posK hj).le,
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (posA h) ha) hd.le]

namespace Sheet
variable (h : Sheet w)
include h
theorem above (hv : High w) : Lifted (-1) w := by
  have hr : 0<ell w := by rw [coeff h.h];exact mul_pos (mul_pos h.h.hC (span_pos h.h)) hv
  exact lit_lift h.h h.hs (.inl ⟨h.ht,by linarith only [hr]⟩) (.inl rfl)
theorem saddle_val : w.B*tr w.f w.s=w.k*b w*(a w-lip w) := by
  rw [chase h.h,h.ht,mul_zero,zero_add]
  linear_combination b w*lip_id h.h
theorem saddle_neg (hl : a w<lip w) : tr w.f w.s<0 := by
  apply neg_of_mul_neg_right _ (h.h.hC.trans h.h.hB).le
  rw [h.saddle_val]
  exact mul_neg_of_pos_of_neg (mul_pos h.h.posK (posB h.h)) (sub_neg.mpr hl)
theorem low_neg (hl : Low w) : L w<0 := by
  by_contra! hn
  obtain ⟨hh,hj⟩ := higher h.h h.hs hn
  rcases hl with hl|hl
  · have he := (lip_id h.h).symm ▸ mul_neg_of_pos_of_neg h.h.posK (sub_neg.mpr hl)
    exact he.not_gt (mul_pos (rise_pos h.h) (sub_pos.mpr hh))
  exact hj.not_ge hl
theorem below (hl : Low w) : Lifted 1 w := by
  have he : ell w<0 := by
    rw [coeff h.h];exact mul_neg_of_pos_of_neg (mul_pos h.h.hC (span_pos h.h)) (h.low_neg hl)
  rcases lt_or_ge (a w) (lip w) with hh|hh
  · exact lit_lift h.h h.hs (.inl ⟨h.ht,by rwa [one_mul]⟩) (.inr ⟨rfl,h.saddle_neg hh⟩)
  have hd : (lo w).δ≤0 := by
    rw [low_val h.h,h.ht,mul_zero,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos h.h.hC (posB h.h)) (posU h.h)).le
      (hl.resolve_left hh.not_gt)
  have hf := weak_turns h.h h.ht
  have ho : b w≤H w := by
    have ht := (lip_id h.h).symm ▸ mul_nonneg h.h.posK.le (sub_nonneg.mpr hh)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (rise_pos h.h))
  apply raised h.h hf one_ne_zero (by rw [h.ht,mul_zero]) (fun _=>he.ne)
  · have hv := strict h.h (lo w) h.ht.le (mul_nonpos_of_nonneg_of_nonpos
      ((posB h.h).le.trans ho) (by simpa only [lo,one_mul] using hd))
    exact hv.clean.no_neutral (wraps h.h hf)
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  exact (is_finite h.h (pivot h.h hf N) h.hs).2.1.not_ge hd
end Sheet
end Chambers.Skies.Median
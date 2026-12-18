import HoldBorder261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (m u w L cap surplus R X D Box)
open Glide (K)
variable {P:Base} {r:ℝ}
theorem measure (hd:P.d≠0) : P.first/P.d=P.a+3*P.b-P.h*X P:=by
  rw [Glide.ell];unfold X Glide.c K;field_simp;ring
namespace Shut
variable (h:Shut P r)
include h
theorem distinct (ha:0<P.a):X P≠center P ∧ X P≠r:=by
  refine ⟨fun he=>?_,fun he=>?_⟩
  · have hf: P.a+3*P.b-P.h*X P≤0:=(measure h.time.ne').symm ▸ div_nonpos_of_nonpos_of_nonneg h.merit h.time.le
    have hj:P.h=2*P.a*X P:=by rw [he,center,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha.ne')]
    have hm:=h.ticks
    unfold meter R at hm
    rw [hj] at hf hm
    linarith only [hf,hm,ha,mul_nonneg ha.le (sq_nonneg (X P))]
  have hh:=h.angle;rw [he] at hh
  exact hh.not_ge (mul_self_nonneg _)
theorem disjoint (ha:0<P.a) : 0<(w P r)^2+D P:=by
  rcases h.width.eq_or_lt with he|he
  swap;exact add_pos_of_pos_of_nonneg (sq_pos_of_pos he) h.disc
  have hb:=h.contrary ha
  unfold w at he;unfold m at hb
  have hu:P.b<0:=by linarith only [he,hb]
  have hd:0<D P:=by unfold D;linarith only [mul_neg_of_pos_of_neg ha hu,sq_nonneg P.h]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) hd
theorem pause (hk: -1<K P): P.d^2*min 1 (1+K P) ≤ (K P)^2*(K P+3) := by
  have hl: 0<min (1:ℝ) (1+K P):=lt_min zero_lt_one (by linarith only [hk])
  have hm:r^2*min 1 (1+K P)≤P.a:=by
    rcases le_total r 0 with hr|hr
    · linarith only [h.cap_eq,mul_nonpos_of_nonneg_of_nonpos h.time.le hr,
        mul_le_mul_of_nonneg_left (min_le_left 1 (1+K P)) (sq_nonneg r)]
    linarith only [h.cap_eq,mul_le_mul_of_nonneg_right h.split hr,
      mul_le_mul_of_nonneg_left (min_le_right 1 (1+K P)) (sq_nonneg r)]
  have hd:P.d^2≤ (K P*r)^2:=by
    nlinarith only [h.split,h.time]
  linarith only [mul_le_mul_of_nonneg_right hd hl.le,mul_le_mul_of_nonneg_left (hm.trans h.high) (sq_nonneg (K P))]
theorem limit {t:ℝ} (hd:P.d≤t) : |r|≤2*(K P+3)+t^2+1 := by
  have hf: P.d^2≤t^2:=by nlinarith only [h.time,hd]
  rw [abs_le]
  constructor <;> linarith only [h.cap_eq,h.high,hf,sq_nonneg (r-P.d),sq_nonneg (r+1/2),sq_nonneg (r-1/2)]
theorem big {c:ℝ} (hf:-c≤P.first) (hc:2*c≤ -(K P+1)*P.d) (hk:|K P|≤P.d) :
    -(K P+1)≤2*meter P ∧ 1+(X P)^2≤2:=by
  have hh:(K P+1)/2≤P.first/P.d:=(le_div_iff₀ h.time).mpr (by linarith only [hf,hc])
  constructor
  · rw [reading h.time.ne'];linarith only [hh,mul_nonneg h.pos (sq_nonneg (X P))]
  have ht:|X P|≤1:=by rw [X,abs_div,abs_of_pos h.time];exact (div_le_one h.time).mpr hk
  rw [abs_le] at ht
  nlinarith only [ht.1,ht.2]
end Shut
end Chambers.Sct.Hold
import AscendDuetWide261

/-! Quantitative clearance of the passive discriminant. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open FourCycles.One (index Pi)
open Fence.Two (Below)
variable {p : Params} {y : ℝ} {b : FourCycles.Positive.Profile} (h : Reach p b)
include h

theorem Reach.estimate (ha : 1+p.q<p.A*p.k) (hy : y∈Ico (-1) 0) :
    0<4*(1+y)*N p y+(8/9)*index p*p.A*y^2 := by
  have hq := h.left
  have hk := left_k h.toLargerSide
  have hA := h.pos
  let m := index p*p.A
  have hm : 0<m := mul_pos (div_pos hk hq) hA
  have hu : 0≤1+y := by linarith only [hy.1]
  have hv : m*p.q=p.k*p.A := by unfold m index;field_simp
  have hn : p.k*p.A*(p.q+(1+p.q)*y)+p.q*(1+p.q)*y^2≤N p y := by
    have ht := mul_neg_of_pos_of_neg (mul_pos hk (add_pos zero_lt_one hq)) hy.2
    unfold N Params.k at *
    linarith only [ht]
  have hi := mul_le_mul_of_nonneg_left hn (mul_nonneg (show (0:ℝ)≤4 by norm_num) hu)
  rw [←hv] at hi
  rw [show (8/9:ℝ)*index p*p.A=(8/9)*m by unfold m;ring]
  rcases le_total (-(9/10)) y with he|he
  · have h₁ := mul_nonneg hm.le (sq_nonneg (2*p.q+(1+2*p.q)*y))
    have hd : 1<p.q*(1+p.q) := by nlinarith only [h.high_q]
    have h₂ : 0<4*(1+y)*p.q*(1+p.q)-m/9 := by
      have hv : m<3 := (h.wide ha).1
      linarith only [mul_lt_mul_of_pos_left hd (show 0<1+y by linarith only [he]),he,hv]
    linarith only [hi,h₁,mul_pos h₂ (sq_pos_of_neg hy.2)]
  have hc : -1≤p.q+(1+p.q)*y := by
    linarith only [mul_le_mul_of_nonneg_left hy.1 (add_pos zero_lt_one hq).le]
  have hd := mul_le_mul_of_nonneg_left hc (mul_nonneg hu hq.le)
  have he' := mul_le_mul_of_nonneg_left h.right.le hu
  have ht : 0<4*(1+y)*p.q*(p.q+(1+p.q)*y)+8/9*y^2 := by nlinarith only [he,he',hd]
  have hs : 0≤(1+y)*p.q*(1+p.q)*y^2 := by positivity
  linarith only [hi,mul_pos hm ht,hs]

theorem Reach.factor (hh : 1+index p*p.A≤Pi b) (hy : y∈Ico (-1) 0) :
    index p*p.A*(p.A-y)≤(b.ρ-y)*(b.S+y) := by
  have hr := h.toCold.low
  have hv : index p*p.A*p.A≤b.ρ*(b.S+y) := by
    rw [Pi,h.repr.A,le_div_iff₀ h.pos] at hh
    linarith only [hh,hr,mul_le_mul_of_nonneg_left hy.1 b.ρ_pos.le]
  have hw : b.ρ*(p.A-y)≤(b.ρ-y)*p.A := by linarith only [mul_le_mul_of_nonpos_right hr hy.2.le]
  apply le_of_mul_le_mul_right _ h.pos
  linarith only [mul_le_mul_of_nonneg_right hv (sub_pos.mpr (hy.2.trans h.pos)).le,
    mul_le_mul_of_nonneg_right hw (show 0≤b.S+y by linarith only [hy.1,h.high])]

theorem Reach.below : Below p := by
  intro y hy
  have hn := den_pos h.toLargerSide
  have hx := sq_pos_of_neg hy.2
  have hu := sub_pos.mpr (hy.2.trans h.pos)
  have hl := mul_pos (sub_pos.mpr (hy.2.trans b.ρ_pos)) (show 0<b.S+y by linarith only [h.high,hy.1])
  rw [decomposition h.toLargerSide.hp hy.2.ne,h.repr.correction_eq,sub_pos]
  apply (lt_div_iff₀ (mul_pos hn hx)).mpr
  change b.u*(y-b.ρ)*(y+b.S)*(denominator p*y^2)<_
  rcases le_or_gt (p.A*p.k) (1+p.q) with hc|hc
  · have hv := mul_pos (mul_pos b.u_pos hl) (mul_pos hn hx)
    have he := mul_nonneg (mul_nonneg hu.le (show 0≤1+y by linarith only [hy.1])) (small h.toLargerSide hc hy.2)
    linarith only [hv,he]
  have he := mul_pos hu (h.estimate hc hy)
  have hv := mul_le_mul_of_nonneg_right (h.factor (h.large hc) hy) hx.le
  have ht := mul_lt_mul_of_pos_right (h.wide hc).2 (mul_pos hl hx)
  linarith only [he,hv,ht]

end Chambers.Ascend.Duets

import AscendEachPlank261

/-! Collapse of one ordinate relative to the other is
    impossible. Test the restoring sign at 3A/4. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
variable {p : Params}

theorem small_N (h : LargerSide p) (ha : p.A≤p.k/1000) :
    N p (3*p.A/4)< -p.k*p.A/4 := by
  have hq := h.left
  have hk := left_k h
  have hr : p.q*(1+p.q)≤2 := by nlinarith only [h.right,hq]
  have hs : p.k*(1+p.q)≤1 := by unfold Params.k;nlinarith only [sq_nonneg p.q]
  have ht : p.k*(p.q-(1+p.q)*3/4)< -p.k/2 := by
    linarith only [mul_lt_mul_of_pos_left h.right hk]
  have hv := mul_le_mul_of_nonneg_right ha h.pos.le
  have hg := mul_lt_mul_of_pos_right ht h.pos
  have hb := mul_le_mul_of_nonneg_right hr (sq_nonneg p.A)
  have hc := mul_le_mul_of_nonneg_right hs (sq_nonneg p.A)
  unfold N Params.k at *
  linarith only [hv,hg,hb,hc,sq_nonneg p.A]

theorem Strong.lower (h : Strong p) : p.k/1000<p.A := by
  by_contra! ha
  let y := 3*p.A/4
  have hk := left_k h.toLargerSide
  have hy : y∈Ioo 0 p.A := by unfold y;constructor <;> linarith only [h.pos]
  have hh : p.A<1 := by unfold Params.k at ha;linarith only [ha,h.left]
  have hn := small_N h.toLargerSide ha
  have h₁ : (p.A-y)*(1+y)*N p y < -p.k*p.A^2/16 := by
    have hv := mul_lt_mul_of_pos_left hn (mul_pos (sub_pos.mpr hy.2) (add_pos zero_lt_one hy.1))
    have hu := mul_nonneg (mul_nonneg hk.le (sq_nonneg p.A)) hy.1.le
    unfold y at *
    linarith only [hv,hu]
  obtain ⟨b,hb⟩ := h.plank
  have ht := h.below (Ioo_subset_Ioc_self hy)
  have hs := mul_pos (den_pos h.toLargerSide) (sq_pos_of_pos hy.1)
  rw [decomposition h.toLargerSide.hp hy.1.ne',hb.correction_eq,sub_pos] at ht
  replace ht := (lt_div_iff₀ hs).mp ht
  have hx := sub_pos.mpr (hy.2.trans_le hb.upper)
  have hf := add_pos hy.1 b.S_pos
  have h₂ : b.u*denominator p*(b.ρ-y)*(y+b.S)≤1*(4*p.A)*5 := by
    have := h.pos
    gcongr
    · exact hb.weight.le
    · linarith only [hy.1,hb.limit.1]
    · linarith only [hy.2,hh,hb.limit.2]
  have hi := mul_le_mul_of_nonneg_right h₂ (sq_nonneg y)
  have hr := mul_le_mul_of_nonneg_right ha (sq_nonneg p.A)
  have hv := mul_nonneg h.pos.le (sq_nonneg p.A)
  unfold y at ht hi h₁
  linarith only [hi,hr,h₁,ht,hv]

theorem Strong.upper (h : Strong p) : p.A<1000/p.k := by
  have he := h.flip.lower
  change p.k/1000<1/p.A at he
  apply (lt_div_iff₀ (left_k h.toLargerSide)).mpr
  linarith only [(lt_div_iff₀ h.pos).mp he]

end Chambers.Ascend.Duets.OneEach
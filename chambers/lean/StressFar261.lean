import StressSail261
/-! Controlling possible escape along the saddle
trace while the first coefficient decreases. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias)
variable {P Q : Par}
theorem Panel.short (h : Panel P) (hb : bias P≤1) : -1<P.d := by
  have hh:=h.first
  rw [first_eq] at hh
  have hf := mul_le_mul_of_nonpos_left hb (mul_neg_of_neg_of_pos h.side h.toLobe.up).le
  have hx : 0<landing P*P.d+P.u*P.x := by
    unfold d at *;linarith only [hh,hf]
  have hy : 0<P.x:=pos_of_mul_pos_right (by linarith only [hx,mul_neg_of_pos_of_neg h.seat h.trace]) h.toLobe.up.le
  have hp : -P.x*P.r≤landing P:= by
    rw [identity] at hb;unfold W₀ landing at *;linarith only [hb,h.radial]
  have hr : P.r*P.d<P.u:=lt_of_mul_lt_mul_left (a:=P.x) (by
    linarith only [hx,mul_le_mul_of_nonpos_right hp h.trace.le]) hy.le
  have he : P.r<P.d:=lt_add_of_pos_left P.r hy
  have hg:=mul_lt_mul_of_neg_right he h.trace
  nlinarith only [h.box.high,hr,hg]

theorem Box.large_D (h : Box P) (hd : P.d<0) (hb : 1<bias P) : 0<D P := by
  rcases h.first.eq_or_lt with hf|hf
  · rw [D_first,←hf,mul_zero,add_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h.up (sq_nonneg _)) (mul_pos (sub_pos.mpr hb) (sq_pos_of_ne_zero hd.ne))
  exact h.positive_D hf

theorem Box.upper_J (h : Box P) (hd : P.d≤ -1) : J P≤16*P.d^2 := by
  have he:=h.xi_range.1
  have hk:=mul_le_mul_of_nonpos_right he (mul_nonpos_of_nonpos_of_nonneg h.trace h.hot.le)
  have hr : bias P≤ -3*P.d:=by linarith only [h.top,hd]
  have hh:=mul_self_le_mul_self h.hot.le hr
  have ht:=mul_le_mul_of_nonneg_left hr (show 0≤ -2*P.d by linarith only [hd])
  unfold J
  linarith only [hk,hh,ht,mul_le_mul_of_nonneg_right h.high (sq_nonneg P.d)]

theorem Box.far (h : Box P) (hd : P.d≤ -1) (hb : 1<bias P)
    (hf : 2*P.first≤(1-bias P)*P.d) : (bias P-1)/32≤speed P := by
  have hm : (bias P-1)*P.d^2≤2*D P:=by
    rw [D_first]
    linarith only [mul_le_mul_of_nonpos_right hf h.trace,mul_nonneg h.up (sq_nonneg (bias P))]
  have hs : sum P≤16*P.d^2*spread P:=by
    unfold sum spread
    linarith only [mul_le_mul_of_nonneg_left (h.upper_J hd) h.up,mul_nonneg (sq_nonneg P.d) h.angle,
      mul_nonneg (mul_nonneg h.up h.low) (sq_nonneg P.d)]
  have hd' : P.d<0:=by linarith only [hd]
  have hh:=mul_le_mul_of_nonneg_left hs (sub_pos.mpr hb).le
  have ht:=mul_le_mul_of_nonneg_right hm (h.spread_pos hd').le
  unfold speed price
  rw [div_mul_eq_mul_div,le_div_iff₀ (h.sum_pos hd')]
  linarith only [hh,ht]

theorem Panel.lower_speed (h : Panel P) (hb : 1<bias P) :
    ∃k>0,∀Q : Par,Box Q → Q.d≤P.d → bias Q=bias P → Q.first≤P.first → k<speed Q := by
  let r:=P.d-2-2*P.first/(bias P-1)
  have hr : r<P.d-2:=sub_lt_self _ (div_pos (mul_pos (by norm_num) h.first) (sub_pos.mpr hb))
  let S:=space r (bias P)∩{p:Par | p.d≤P.d}
  have hk : IsCompact S:=(compact h.box.hot h.box.top).inter_right (isClosed_le cont_trace continuous_const)
  have he (q : Par) (hq : q∈S) : 0<speed q ∧ ContinuousAt speed q := by
    have hu:=hq.1.1
    have hh : q.d<0:=lt_of_le_of_lt hq.2 h.trace
    exact ⟨mul_pos (div_pos (hu.large_D hh (hq.1.2.2.symm ▸ hb)) (hu.sum_pos hh)) (hu.spread_pos hh),hu.speed_at hh⟩
  have hp : P∈S:=⟨⟨h.box,by linarith only [hr],rfl⟩,le_refl P.d⟩
  obtain ⟨q,hq,hmin⟩:=hk.exists_isMinOn ⟨P,hp⟩ (fun p h=>(he p h).2.continuousWithinAt)
  obtain ⟨k,hk,h₁⟩:=exists_between (lt_min (he q hq).1 (show 0<(bias P-1)/32 by positivity))
  refine ⟨k,hk,fun Q hQ hd ha hf=>?_⟩
  rcases le_or_gt r Q.d with hw|hw
  · exact (lt_min_iff.mp h₁).1.trans_le (hmin (show Q∈S from ⟨⟨hQ,hw,ha⟩,hd⟩))
  have ht : 2*Q.first≤(1-bias Q)*Q.d := by
    rw [ha]
    have hv:=(div_lt_iff₀ (sub_pos.mpr hb)).mp
      (show 2*P.first/(bias P-1)< -Q.d by unfold r at hw;linarith only [hw,h.trace])
    linarith only [hv,hf]
  exact (lt_min_iff.mp h₁).2.trans_le (ha ▸ hQ.far (by linarith only [hr,hw,h.trace]) (ha.symm ▸ hb) ht)

def rail (k : ℝ) (P : Par) := k*P.d-P.first
theorem rail_cont (k : ℝ) : Continuous (rail k) := (continuous_const.mul cont_trace).sub cont_first
theorem Panel.finite (h : Panel P) : ∃k R:ℝ,
    (∀q:Par,Panel q → bias q=bias P → rail k P≤rail k q → R≤q.d) ∧
    (∀q:Par,Box q → q.d≤P.d → bias q=bias P → rail k P≤rail k q → 0<q.a → k<speed q) := by
  rcases le_or_gt (bias P) 1 with hb|hb
  · exact ⟨0,-1,fun _ hh ha _=>(hh.short (ha.trans_le hb)).le,fun _ hh hd _ _ ha=>hh.velocity (hd.trans_lt h.trace) ha⟩
  obtain ⟨k,hk,he⟩:=h.lower_speed hb
  refine ⟨k,rail k P/k,?_,?_⟩
  · intro q hq _ ha
    rw [div_le_iff₀ hk];unfold rail at *;linarith only [ha,hq.first]
  intro q hq hd ht ha _
  apply he _ hq hd ht
  unfold rail at ha;linarith only [ha,mul_le_mul_of_nonneg_left hd hk.le]
end Chambers.Fence.Crowd.Stress

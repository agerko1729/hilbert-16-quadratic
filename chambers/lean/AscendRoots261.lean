import AscendBox261

/-! Strict positivity of the force on the short negative wing, also
in the closure of the parameter bounds for three orbits. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles Saddle One
variable {p : Params} {b : Positive.Profile} {y : ℝ}

def N (p : Params) (y : ℝ) := p.q*(1+p.q)*y^2+(1-p.q)*(p.A-1)*(1+p.q)*y+(1-p.q)*p.q*p.A

theorem decomposition (hp : p.saddleRange) (hy : y≠0) :
    p.R y = (p.A-y)*(1+y)*N p y / ((1-p.q)*(1+2*p.q)^2*y^2)-Positive.correction p y := by
  have hk := hp.2.1
  have hv := hp.2.2.2
  have ha := hp.1
  change 1-p.q≠0 at hk
  dsimp [N,Positive.correction,Params.α,Params.β,Params.θ,Params.γ,Params.k,Params.R,Params.xNull,Params.t]
  generalize he : 1+2*p.q=c at hv ⊢
  field_simp
  rw [←he]
  ring

namespace Box
theorem right_bound (h : Box p b) : p.A*(1-p.q)<1+p.q := by
  have he := h.radius.trans_lt h.roof
  have hx := mul_lt_mul_of_pos_right he (sub_pos.mpr h.basic.2.2)
  linarith only [hx,h.large]

theorem positive_N (h : Box p b) (ha : 1-p.q < p.A*(1+p.q)) : 0<N p y := by
  have hq := h.basic.2.1
  have hk := sub_pos.mpr h.basic.2.2
  have hh := h.right_bound
  have he : 4*p.q*N p y =
      (1+p.q)*(2*p.q*y+(1-p.q)*(p.A-1))^2 +
        (1-p.q)*(1+p.q-p.A*(1-p.q))*(p.A*(1+p.q)-(1-p.q)) := by unfold N;ring
  apply pos_of_mul_pos_right _ (show 0≤4*p.q by positivity)
  rw [he]
  positivity

theorem negative_N (h : Box p b) (hy : y<0) : 0<N p y := by
  have ha := h.basic.1
  have hq := h.basic.2.1
  have hk := sub_pos.mpr h.basic.2.2
  rcases lt_or_ge 1 p.A with hh|hh
  · exact h.positive_N (by nlinarith)
  have hv := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) hy.le
  rw [N,show (1-p.q)*(p.A-1)*(1+p.q)*y=(1-p.q)*(1+p.q)*((p.A-1)*y) by ring]
  positivity

theorem short (h : Box p b) (hy : -1≤y) (hr : y<p.A) (he : y≠0) (hn : 0≤N p y) : 0<p.R y := by
  rw [decomposition h.hp he,h.correction_eq]
  have hq := h.basic.2.1
  have hk := sub_pos.mpr h.basic.2.2
  have ha := sub_pos.mpr hr
  have hh : 0≤1+y := by linarith
  exact sub_pos.mpr (lt_of_lt_of_le
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (sub_neg.mpr (hr.trans_le h.left)))
      (by linarith [h.one])) (by positivity))

theorem opposite (h : Box p b) (hy : y∈Ico (-1) 0) : 0<p.R y :=
  h.short hy.1 (hy.2.trans h.basic.1) hy.2.ne (h.negative_N hy.2).le

theorem weak (h : Box p b) : 0≤p.R p.A := by
  rw [decomposition h.hp h.basic.1.ne',h.correction_eq,sub_self,zero_mul,zero_mul,zero_div,zero_sub]
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos b.u_pos.le (sub_nonpos.mpr h.left)) (add_pos h.basic.1 b.S_pos).le)

end Box
end Chambers.Ascend

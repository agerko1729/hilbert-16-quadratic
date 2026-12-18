import SpokeHub261

/-! A nonnegative active trace persists under increasing trace shift.
    In the positive-slope case the second components of the two
    linearizations on their secant have sum zero. This forces the
    saddle abscissa to be strictly less than one. -/
open Set Filter
noncomputable section
namespace Chambers.Twin.Pair
variable {a : Pair} {s t x y : ℝ}

def Favourable (a : Pair) := 0≤a.offsetR ∨ (0<a.μ ∧ 0≤a.β)

theorem Hub.secant (u : a.Hub s x) :
    (2*a.v*(a.ρ+a.μ*x+1)+a.β*x)*(a.ρ+a.μ*x-1) + (a.traceR s x+a.g*x+s)*x=0 := by
  have he := u.eq
  unfold cross linearR gapR at he
  simp [traceR,tr,notch,form]
  linear_combination 2*he

theorem Hub.before (u : a.Hub s x) (h : a.RailData) (hs : 0≤s) (hd : 0≤a.traceR s x)
    (hx : 0<x) (hb : 0≤a.β) : a.ρ+a.μ*x<1 := by
  by_contra! hm
  have hh : 0<a.ρ+a.μ*x+1 := by linarith only [hm]
  have hc := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) h.good.2.1.le)
    hh.le) (mul_nonneg hb hx.le)) (sub_nonneg.mpr hm)
  have ht := mul_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hd (mul_pos h.good.1 hx)) hs) hx
  linarith only [u.secant,hc,ht]

theorem Hub.ahead (u : a.Hub s x) (w : a.Hub t y) (h : a.RailData)
    (hg : a.Favourable) (hs : 0≤s) (hst : s<t) (hd : 0≤a.traceR s x) : 0<a.traceR t y := by
  have hk := sub_pos.mpr (u.shrinks w h hst)
  rcases hg with hm|⟨hm,hb⟩
  · have he : (a.traceR t y-a.traceR s x)*(x*y)=(x-y)*(a.gapR+a.offsetR*(x*y)) := by
      linear_combination x*w.trace-y*u.trace
    have hr := mul_pos hk (add_pos_of_pos_of_nonneg h.gap_pos (mul_nonneg hm (u.product w).le))
    rw [←he] at hr
    exact hd.trans_lt (sub_pos.mp (pos_of_mul_pos_left hr (u.product w).le))
  have hx := pos_of_mul_pos_right u.side hm.le
  have hy := pos_of_mul_pos_right w.side hm.le
  have hu := u.before h hs hd hx hb
  have hh : 0<a.gapR-a.v*a.μ*a.ρ*x := by
    have hw : a.ρ<1 := by linarith only [hu,u.side]
    have hv : a.ρ*(a.ρ+a.μ*x)<1 := by
      rcases le_total a.ρ 0 with hr|hr
      · nlinarith only [h.good.2.2,mul_nonpos_of_nonpos_of_nonneg hr u.side.le]
      nlinarith only [hw,mul_le_mul_of_nonneg_left hu.le hr]
    unfold gapR
    nlinarith only [mul_pos h.good.2.1 (sub_pos.mpr hv)]
  have he : a.traceR t y*(x^2*y)=a.traceR s x*(x*y^2)+(x-y)*
      (a.gapR*(x-y)+2*(a.gapR-a.v*a.μ*a.ρ*x)*y) := by
    linear_combination x^2*w.trace-y^2*u.trace
  have hv : 0<a.gapR := h.gap_pos
  have hz : 0<a.traceR t y*(x^2*y) := by rw [he];positivity
  exact pos_of_mul_pos_left hz (by positivity)

theorem RailData.after (h : a.RailData) (hg : a.Favourable)
    (hs : 0≤s) (hd : 0≤a.traceR s (a.saddleRoot s)) (hst : s<t) : a.Rises t :=
  (h.hub t).rises h ((h.hub s).ahead (h.hub t) h hg hs hst hd)

end Chambers.Twin.Pair
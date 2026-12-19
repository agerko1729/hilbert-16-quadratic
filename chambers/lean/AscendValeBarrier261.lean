import AscendValeStrip261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles Confinement
open ChamberWeakBound (X)
variable {v : ℝ}

theorem crash_value (h : Mark p) (c : Crash p v) :
    p.β= -p.q*p.A*(p.t/v)^2+p.A*(p.t/v)-(1+p.q)*p.t^2/v+
      p.C*(1-v)-(1+p.q)*p.t^2*(p.A-1) := by
  have hh : (p.A+v)*(p.β+p.q*p.A*(p.t/v)^2-p.A*(p.t/v)+(1+p.q)*p.t^2/v-
      p.C*(1-v)+(1+p.q)*p.t^2*(p.A-1))=p.R (-v) := by
    rw [p.R_expand (neg_ne_zero.mpr c.low.ne'),←exchange h,←h.ceiling]
    unfold Shelf.red ceiling Params.t
    have hv := c.low
    have hq := h.bank
    generalize hk : 1+2*p.q=k at hq ⊢
    field_simp
    rw [←hk];ring
  rw [c.zero,mul_eq_zero] at hh
  have hv := hh.resolve_left (add_pos h.toArea.pos c.low).ne'
  linarith only [hv]

theorem crash_bound (h : Mark p) (c : Crash p v) :
    p.β<p.A/(4*p.q)+max 0 p.C-(1+p.q)*p.t^2*(p.A-1) := by
  have hq := c.positive
  have hp := h.toArea.pos
  have ht := h.toArea.t_pos
  have hv := c.low
  have he := c.high
  have hh : -(p.q*p.A)*(p.t/v)^2+p.A*(p.t/v)≤p.A/(4*p.q) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg hp.le (sq_nonneg (2*p.q*(p.t/v)-1))]
  have hi : 0<(1+p.q)*p.t^2/v := by positivity
  have hj : p.C*(1-v)≤max 0 p.C := by
    rcases le_total 0 p.C with hx|hx
    · rw [max_eq_right hx];linarith only [mul_nonneg hx hv.le]
    rw [max_eq_left hx];exact mul_nonpos_of_nonpos_of_nonneg hx (sub_nonneg.mpr he.le)
  rw [crash_value h c]
  linarith only [hh,hi,hj]

theorem far_simple (h : Mark p) (hq : 33/100≤p.q) (hc : -(1/100)≤p.C) : SimpleZeros (model p) := by
  by_contra he
  obtain ⟨v,c⟩ := h.toArea.crash h.zero h.toArea.pos h.positive he
  have ht : 3/5≤p.t := by
    rw [Params.t,←one_div,le_div_iff₀ h.bank];linarith only [h.high]
  have hs : 47/100≤(1+p.q)*p.t^2 := by
    have hm : ((3/5:ℝ)^2)≤p.t^2 := by gcongr
    have hu := mul_le_mul (show 133/100≤1+p.q by linarith) hm (by norm_num) (by linarith)
    linarith only [hu]
  have hh : 9/20≤2*(p.θ-p.C) := by
    have hu := mul_le_mul hq hs (by norm_num) c.positive.le
    have hk := h.k_pos
    have hv : (p.θ-p.C)*p.k=p.q*((1+p.q)*p.t^2) := by
      unfold Params.θ Params.t;have := h.bank;field_simp;ring
    by_contra! hn
    have hw := mul_lt_mul_of_pos_right hn h.k_pos
    unfold Params.k at hv hw
    linarith only [hq,hu,hv,hw]
  have hv : p.A/(4*p.q)≤(4/5)*p.A := by
    rw [div_le_iff₀ (by have := c.positive;positivity)]
    linarith only [mul_le_mul_of_nonneg_right hq h.toArea.pos.le,h.toArea.pos]
  have he := crash_bound h c
  have hm := h.toArea.large
  have ha := mul_le_mul_of_nonneg_right hs (show 0≤p.A-1 by linarith)
  have hb := mul_le_mul_of_nonneg_right hh (show 0≤1+p.A by linarith)
  rcases le_total 0 p.C with ht|ht
  · rw [max_eq_right ht] at he
    linarith only [he,h.beta,ha,hb,hv,hm,mul_nonneg ht h.toArea.pos.le,ht]
  rw [max_eq_left ht] at he
  linarith only [he,h.beta,ha,hb,hv,hm,mul_le_mul_of_nonneg_right hc h.toArea.pos.le,hc]

end Chambers.Ascend.Basin.Vale

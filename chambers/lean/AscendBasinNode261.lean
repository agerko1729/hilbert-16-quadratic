import AscendBasinEqual261

/-! In the indefinite sink strip every opposite
real zero has real spectrum. The pole clears
to a quartic with a uniform quadratic lower estimate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement
variable {p : Params} {m : Plane}

theorem Area.spec (h : Area p) (v : ℝ) (hv : 0<v) :
    v^2*((p.h (-v))^2-4*v*Confinement.slope p (-v))=
      p.A^2*(2*p.t-1)^2 + 2*p.A*(p.A-1)*(2*p.t-1)*v +
      (p.A^2-4*p.A+1)*v^2 + (2*(p.A-1)-4*p.e)*v^3+(1+8*p.C)*v^4 := by
  have ht := h.bank.ne'
  unfold Params.h Confinement.slope Confinement.c₁ Confinement.c₂ Params.t
  generalize he : 1+2*p.q=t at ht ⊢
  field_simp
  rw [←he];ring

theorem Area.node (h : Area p) (hc : 0≤p.C) (he : p.field.eval m=0) (hy : m.2<0) :
    4*p.field.det m<(p.field.trace m)^2 := by
  obtain ⟨_,_,_,hd,ht⟩ := axis_zero h he
  rcases h.ne.lt_or_gt with hq|hq
  · have hh : p.field.det m<0 := hd.trans_lt (mul_neg_of_pos_of_neg (neg_pos.mpr hy) (h.lower_slope hq hy))
    linarith only [hh,sq_nonneg (p.field.trace m)]
  let v := -m.2
  have hv : 0<v := neg_pos.mpr hy
  have hp := h.spec v hv
  rw [show -v=m.2 from neg_neg _,←ht] at hp
  have hh : 3/5<p.t := by
    unfold Params.t
    rw [←one_div,lt_div_iff₀ h.bank]
    linarith only [h.high]
  have h₁ : 4/5<2*p.A*(p.A-1)*(2*p.t-1) := by
    have ha : 2<p.A*(p.A-1) := by nlinarith only [h.large,sq_nonneg (p.A-2)]
    linarith only [ha,hh,mul_pos (sub_pos.mpr ha) (sub_pos.mpr hh)]
  have h₂ : -3≤p.A^2-4*p.A+1 := by nlinarith only [sq_nonneg (p.A-2)]
  have h₃ : 3<2*(p.A-1)-4*p.e := by
    have he := p.interpolate_e h.pos h.bank.ne'
    have hj : 1/4<p.C+(1+p.q)*p.t^2 := by
      linarith only [sq_nonneg (p.t-3/5),mul_nonneg hq.le (sq_nonneg p.t),hh,hc]
    linarith only [he,h.alpha,h.back,h.theta,h.large,hj,
      mul_pos (sub_pos.mpr h.large) (sub_pos.mpr hj)]
  have hu : 0<(4/5:ℝ)*v-3*v^2+3*v^3 := by
    linarith only [hv,mul_nonneg hv.le (sq_nonneg (v-1/2))]
  have hn : 0<v^2*((p.field.trace m)^2-4*v*Confinement.slope p m.2) := by
    rw [hp]
    linarith only [hu,mul_lt_mul_of_pos_right h₁ hv,mul_le_mul_of_nonneg_right h₂ (sq_nonneg v),
      mul_lt_mul_of_pos_right h₃ (pow_pos hv 3),mul_nonneg (sq_nonneg p.A) (sq_nonneg (2*p.t-1)),
      mul_nonneg (show 0≤1+8*p.C by positivity) (pow_nonneg hv.le 4)]
  have hx := pos_of_mul_pos_right hn (sq_nonneg v)
  rw [hd];change 4*(v*_)<_
  linarith only [hx]

end Chambers.Ascend.Basin

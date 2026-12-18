import SkiesHome261

/-! The weak and strong eastern return persists while
moving toward the invariant line. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Wheel Skies Chart
variable {w : Data} {t X : ℝ} (h : w.Roots)
include h

theorem ridge_E (ht : t∈Ico 0 (1/w.A)) (X : ℝ) :
    (w.ridge t X).U₂ (w.ridge t X).v=w.amp t*(w.grade t-X) := by
  rw [Etrace,ridge_excess]
  have hh : (w.ridge t X).Elimit=
      (w.k+1)*(w.lesser t)^2+w.k*w.spanS t*w.lesser t+w.k*w.spanP t := by
    rw [←w.span_id,←h.prod_id ht];unfold Elimit ridge weave;ring
  rw [hh];unfold grade lesser spanS spanP amp Elimit
  have hs : 1+t*w.v≠0 := by rw [mul_comm t];exact (h.start_amp ht.1).ne'
  field_simp [hs,(h.start_amp ht.1).ne'];ring

theorem ridge_W (ht : t∈Ico 0 (1/w.A)) (X : ℝ) :
    (w.ridge t X).d=(1+w.v*t)*(X-w.Wlimit-t*w.A*(X+w.A*w.v)) := by
  rw [Wtrace,ridge_excess]
  have hh : (w.ridge t X).Wlimit=
      (w.k+1)*(w.further t)^2-w.k*w.spanS t*w.further t+w.k*w.spanP t := by
    rw [←w.span_id,←h.prod_id ht];unfold Wlimit ridge weave;ring
  rw [hh];unfold further spanS spanP amp Wlimit;ring

theorem ridge_W_neg (ht : t∈Ico 0 (1/w.A)) (hp : 0≤X) (hq : X≤w.excess) (hd : w.d<0) :
    (w.ridge t X).d<0 := by
  rw [h.ridge_W ht]
  apply mul_neg_of_pos_of_neg (h.start_amp ht.1)
  rw [w.Wtrace] at hd
  linarith only [hq,hd,mul_nonneg (mul_nonneg ht.1 h.posA.le) (add_nonneg hp (mul_pos h.posA h.v).le)]

theorem grade_lim (ht : t∈Ico 0 (1/w.A)) : 0<w.grade t ∧ w.grade t≤w.Elimit := by
  let u := w.ridge t 0
  have hh := h.ridge_E ht 0
  have hu : u.Roots := h.ridge_good ht
  have hp : 0<u.Elimit := add_pos
    (add_pos (mul_pos hu.hk (sq_pos_of_pos hu.v)) (mul_pos (mul_pos hu.posK (add_pos hu.posB hu.hC)) hu.v))
    (mul_pos (mul_pos hu.posK hu.posB) hu.hC)
  have hb : 0<w.Elimit := add_pos
    (add_pos (mul_pos h.hk (sq_pos_of_pos h.v)) (mul_pos (mul_pos h.posK (add_pos h.posB h.hC)) h.v))
    (mul_pos (mul_pos h.posK h.posB) h.hC)
  rw [Etrace,ridge_excess,mul_zero,sub_zero,sub_zero] at hh
  exact ⟨pos_of_mul_pos_right (hh.symm ▸ hp) (h.boost ht).le,
    sub_le_self _ (div_nonneg (mul_nonneg (mul_nonneg h.v.le ht.1)
      (add_pos hb (mul_pos h.posA h.v)).le) (h.start_amp ht.1).le)⟩

theorem move_east (ht : t∈Ico 0 (1/w.A)) (he : w.Right) : (w.trackEast t).Right := by
  unfold trackEast
  rcases le_or_gt (w.grade t) w.excess with hv|hv
  · rw [min_eq_right hv]
    exact (h.ridge_good ht).weak_east (by rw [h.ridge_E ht,sub_self,mul_zero])
  rw [min_eq_left hv.le]
  let v := w.ridge t w.excess
  have hr : v.Roots := h.ridge_good ht
  have hg := h.home_push ht w.excess
  have hp : act (w.squareR t) v.r+w.pivotR t=w.r := h.home_r ht _
  have hb := hg.eigenvalues v.r
  rw [hp] at hb
  have hc := (frame_zeros hg v.r).mpr hr.zn.2.2
  rw [hp] at hc
  have h₁ : 0<tr w.f w.r := by rw [h.east_sign,w.Etrace];exact div_pos (sub_pos.mpr (hv.trans_le (h.grade_lim ht).2)) h.v
  have h₂ : 0<tr (w.backR t w.excess) w.r := by
    rw [hb.1,hr.east_sign]
    have hu : v.U₂ v.v=w.amp t*(w.grade t-w.excess) := h.ridge_E ht _
    rw [hu];exact div_pos (mul_pos (h.boost ht) (sub_pos.mpr hv)) hr.v
  have hh : Tests.Present (field (w.backR t w.excess)) w.r := by
    apply Binest.carry he h.zn.2.2 (mul_pos h₁ h₂) hc (hb.2.symm ▸ hr.marked.2.2.2)
      (simple_push hg hr.regular_roots) (mt hg.inverse.infinity hr.chart.infty.1)
    intro K hK q hq
    obtain ⟨hy,hL⟩ := h.east_disk hK hq
    constructor
    · obtain ⟨x,rfl⟩ := surj_frame hg q
      intro hx
      have he : vel v.f x=0 := (frame_zeros hg _).mp hx
      change (w.homeR t x).2<0 at hy
      rw [w.homeR_id] at hy
      have hu : x.2<0 := neg_of_mul_neg_right (by linarith only [hy,ht.1]) (h.boost ht).le
      rw [hr.alone he hu.le,hp]
    have hw := h.home_wedge ht q w.excess
    rw [shade_self] at hw
    have ha : w.r.2<0 := by rw [w.mark];exact div_neg_of_neg_of_pos (by norm_num) h.v
    rw [handed,Tilt.hand h.chart.1,hw]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_pos_of_neg h₁ ha).le
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) h.posK.le) (sq_nonneg _)) hL.le)
  rw [←hp] at hh
  have hu := present_push hg.inverse hh
  change Tests.Present (field v.f) v.r
  simpa [act_add,inv_act _ _ hg.nonsingular,add_assoc] using hu

end Chambers.Trine.Data.Roots
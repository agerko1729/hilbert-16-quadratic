import SkiesClamp261

/-! A hypothetical later western circuit would force an earlier
western orbit. The earlier saddle is strictly outside the
closed region of the circuit. -/
open Set Function
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel
theorem lift_frame {M : Matrix2} {u : Plane} {g f : Coeff} (h : Pushes M u f g) (a : Coeff) :
    ∃b,Pushes M u b a := by
  have hF := change_spec (inv M) (-act (inv M) u) a h.inverse.nonsingular
  refine ⟨change (inv M) (-act (inv M) u) a,Binest.push_vel h.nonsingular ?_⟩
  intro p
  have he := hF.forward (act M p+u)
  rw [act_add,inv_act _ _ h.nonsingular,add_neg_cancel_right] at he
  rw [he,act_inv _ _ h.nonsingular]

end Chambers.Skies
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Wheel Skies Chart
variable {w : Data} {t X : ℝ} (h : w.Roots)
include h

theorem only_w {x : Plane} (hz : vel w.f x=0) (hx : 0<x.2) (hy : x.2<1/w.B) : x=w.p := by
  rcases h.every_zero hz with he|he|he|he
  · exact he
  · have hh : w.q.2=1/w.C := by simp [q,row,FourRoots.Row.q,pt]
    rw [he,hh] at hy
    exact (hy.not_gt (one_div_lt_one_div_of_lt h.hC h.hB)).elim
  · rw [he,w.mark] at hx
    exact (hx.not_gt (div_neg_of_neg_of_pos (by norm_num) h.v)).elim
  rw [he,w.seat] at hy
  exact (lt_irrefl _ hy).elim

theorem reverse_occupation (hd : w.d<0) (hq : X≤w.excess) (hh : (w.shade X).Left) : w.Left := by
  have hz := (h.shade_good X).skew_left hh (sub_nonneg.mpr hq)
    (show (w.shade X).d+(w.excess-X)≤0 from by change w.d+(X-w.excess)+(w.excess-X)≤0;linarith only [hd])
  rw [show (w.shade X).skew (w.excess-X)=w by
    change {w with d:=w.d+(X-w.excess)+(w.excess-X)}=w
    rw [show w.d+(X-w.excess)+(w.excess-X)=w.d by ring]] at hz
  exact hz

theorem project_sweep (ht : t∈Ioo 0 (1/w.A)) {N : Network (w.ridge t X).f}
    (hN : N.Pivot (w.ridge t X).p) {q : Plane} (hq : q∈Binest.Disk (w.ridge t X).p (affine '' N.support)) :
    0<(w.homeR t q).2 ∧ (w.homeR t q).2<1/w.B ∧ w.splitLine (w.homeR t q)≤0 := by
  have hi : t∈Ico 0 (1/w.A) := ⟨ht.1.le,ht.2⟩
  obtain ⟨ha,hb,hc⟩ := (h.ridge_good hi).net_box hN hq
  rw [h.split_home hi X,w.homeR_id]
  change q.2≤1/w.upperRoot t at hb
  exact ⟨add_pos (mul_pos (h.boost hi) ha) ht.1,
    (add_le_add_left (mul_le_mul_of_nonneg_left hb (h.boost hi).le) t).trans_lt (h.underB ht),hc⟩

theorem ward_west (ht : t∈Ioo 0 (1/w.A)) (hq : X≤w.excess) (hd : w.d<0)
    {N : Network (w.ridge t X).f} (hN : N.Pivot (w.ridge t X).p) : w.Left := by
  let v := w.ridge t X
  let a := w.shade X
  have hi : t∈Ico 0 (1/w.A) := ⟨ht.1.le,ht.2⟩
  have hv : v.Roots := h.ridge_good hi
  have ha : a.Roots := h.shade_good X
  have hS : Ribbon v.f v.p N.support := .inr ⟨_,hN,rfl⟩
  have hT : tr v.f v.p<0 := by rw [hv.west_sign];exact div_neg_of_neg_of_pos (hv.high hS) hv.posA
  have hH : handed v.f v.p<0 := by
    rw [handed,Tilt.hand hv.chart.1];exact mul_neg_of_neg_of_pos hT (by rw [v.pole];exact one_div_pos.mpr hv.posA)
  have hg := h.home_push hi X
  obtain ⟨b,hb⟩ := lift_frame hg a.f
  have he : act (w.squareR t) v.p+w.pivotR t=a.p := h.home_p hi _
  have he' := hb.eigenvalues v.p
  rw [he] at he'
  have hy : tr b v.p<0 := by
    rw [←he'.1,ha.west_sign]
    apply div_neg_of_neg_of_pos _ ha.posA
    change w.d+(X-w.excess)<0;linarith only [hd,hq]
  have hz : vel b v.p=0 := (frame_zeros hb _).mp (by rw [he];exact ha.zn.1)
  have hm : Tests.Present (field b) v.p := by
    refine net_sink hN (hv.finite_net hN) hT hv.regular_roots hv.chart.infty.1 hz
      (he'.2 ▸ ha.marked.1.2) hy (simple_push hb.inverse ha.regular_roots) (mt hb.infinity ha.chart.infty.1) ?_ ?_
    · intro q hq he'
      obtain ⟨hp,hq,_⟩ := h.project_sweep ht hN hq
      have hh : vel a.f (w.homeR t q)=0 := (frame_zeros hb _).mpr he'
      have hq' := ha.only_w hh hp hq
      have hh := congrArg (act (inv (w.squareR t))) (add_right_cancel (hq'.trans he.symm))
      rwa [inv_act _ _ hb.nonsingular,inv_act _ _ hb.nonsingular] at hh
    intro q hq
    apply mul_nonneg_of_nonpos_of_nonpos hH.le
    rw [wedge_flip]
    apply neg_nonpos.mpr
    apply nonneg_of_mul_nonneg_right _ (h.home_direct hi)
    rw [←act_wedge,←hb.forward,←hg.forward]
    have hj := (h.project_sweep ht hN hq).2.2
    change 0≤wedge (vel (w.shade X).f (w.homeR t q)) (vel (w.backR t X) (w.homeR t q))
    rw [h.home_wedge hi]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1.le) h.posK.le) (sq_nonneg _)) hj
  have hu := present_push hb hm
  rw [he] at hu
  exact h.reverse_occupation hd hq hu

end Chambers.Trine.Data.Roots
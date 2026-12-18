import SkiesCart261

/-! Both sectors during the finite secant motion. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Trim.Full
open Chambers.Affine Wheel Trine Chart
variable {r : Trim} (h : r.Full) {K : Set Plane} {s : ℝ}
include h

theorem retains (hc : Binest.Circle r.w.f r.w.p K) (hs : r.w.excess<r.bound) :
    ∃L,Binest.Circle r.progress.f r.progress.p L ∧
    Binest.Disk r.progress.p L⊆r.map '' Binest.Disk r.w.p K := by
  have hd : r.w.d<0 := by rw [Data.Wtrace];exact sub_neg.mpr (hs.trans_le h.below)
  have hg : r.progress=r.crop r.w.excess := by rw [progress,drop,min_eq_left hs.le]
  rw [hg]
  have ht : (r.crop r.w.excess).d<0 := by
    rw [h.rateW];exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr h.toOk.ev) h.slope) (sub_neg.mpr hs)
  apply h.root.cartW hc hd (h.roots _) ht h.toOk.direct (h.toOk.west _)
  intro x hx
  obtain ⟨hy,hu,hl⟩ := h.root.west_disk hc hx
  have ha : 0<r.b := h.hc.trans h.hb
  have hm : 0<(r.map x).2 := by rw [midmap];exact div_pos (add_pos_of_pos_of_nonneg hy h.toOk.ec) h.toOk.ap
  have hp : (r.map x).2<1/r.x r.b := by
    rw [midmap]
    have hi := hu.trans_le (one_div_le_one_div_of_le ha h.b.2)
    apply (lt_div_iff₀ (h.toOk.xp ha)).mpr
    change ((x.2+r.e)/r.a)*(r.a*r.b/(1+r.b*r.e))<1
    rw [show (x.2+r.e)/r.a*(r.a*r.b/(1+r.b*r.e))=(x.2+r.e)*r.b/(1+r.b*r.e) by
      field_simp [h.toOk.ap.ne']]
    apply (div_lt_one (h.toOk.plus ha.le)).mpr
    linarith only [(lt_div_iff₀ ha).mp hi]
  constructor
  · intro hz
    have he := (h.roots _).only_w hz hm hp
    have hh := congrArg (act (inv r.M)) (add_right_cancel (he.trans (h.toOk.west _).symm))
    rwa [inv_act _ _ h.toOk.direct.ne',inv_act _ _ h.toOk.direct.ne'] at hh
  have hh : 0≤r.t-r.u*x.2 := by
    apply nonneg_of_mul_nonneg_left _ h.root.posB
    linarith only [h.toOk.span,mul_le_mul_of_nonneg_left ((lt_div_iff₀ h.root.posB).mp hu).le h.toOk.uc]
  change wedge _ (vel _ (r.map x))≤0
  rw [h.back_low,act_wedge]
  have he := h.low_turn r.w.excess x
  rw [Data.shade_self] at he
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos h.toOk.direct.le
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.root.posK.le (sq_nonneg _)) hl.le) hh)

theorem west_progress (hw : r.w.Left) : r.progress.Left := by
  rcases lt_or_ge r.w.excess r.bound with hs|hs
  · rcases hw with ht|⟨K,hK,hp⟩
    · rw [field_trace,h.root.west_sign,div_eq_zero_iff] at ht
      have hh := ht.resolve_right h.root.posA.ne'
      rw [Data.Wtrace] at hh;linarith only [hh,hs,h.below]
    obtain ⟨L,hL,_⟩ := h.retains ⟨hK,hp,h.root.zn.1⟩ hs
    exact .inr ⟨L,hL.orbit,hL.around⟩
  rw [progress,drop,min_eq_right hs];exact h.touches

theorem earlier (hs : 0<s) (he : s≤r.w.excess) (ht : 0<r.w.U₂ r.w.v)
    (hh : r.b<r.w.B) (hn : (r.crop s).Active) : r.w.Right := by
  let v := r.crop s
  let a := r.w.shade s
  have hv : v.Roots := h.roots _
  have ha : a.Roots := h.root.shade_good s
  have hb := h.push s
  have hp : act r.M a.r+r.off=v.r := h.toOk.east s
  have hd := hb.eigenvalues a.r
  have hz := (frame_zeros hb _).mpr ha.zn.2.2
  rw [hp] at hd hz
  have hi : 0<tr (r.fld s) v.r := by rw [hd.1,ha.east_sign];exact div_pos (h.root.east_shade he ht) ha.v
  have hA : Tests.Present (field (r.fld s)) v.r := by
    apply hv.from_active hn (h.rateE hs he ht) hz (hd.2.symm ▸ ha.marked.2.2.2)
      hi (simple_push hb ha.regular_roots) (mt hb.inverse.infinity ha.chart.infty.1)
    · intro x hx hl
      obtain ⟨y,rfl⟩ := surj_frame hb x
      change (r.map y).2<0 at hx
      change 0<(r.crop s).splitLine (r.map y) at hl
      rw [h.toOk.split] at hl
      rw [midmap] at hx
      have hy : y.2<0 := by linarith only [(div_lt_iff₀ h.toOk.ap).mp hx,h.toOk.ec]
      refine ⟨fun hz=>?_,?_⟩
      · rw [ha.east_sole hy ((frame_zeros hb _).mp hz),hp]
      rw [hb.forward,wedge_flip,neg_nonpos]
      change 0≤wedge _ (vel (r.crop s).f (r.map y))
      rw [h.back_low,act_wedge,h.low_turn]
      exact mul_nonneg h.toOk.direct.le (mul_nonneg (mul_nonneg (mul_nonneg h.root.posK.le (sq_nonneg _))
        (pos_of_mul_pos_right hl h.toOk.dp.le).le)
        (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos h.toOk.uc hy.le).trans h.toOk.tc)))
    intro x hx hl hs'
    let y := act (inv r.M) x
    have hm : x=act r.M y := (act_inv _ _ hb.nonsingular).symm
    rw [hm] at hx hl hs' ⊢
    change 0<(r.crop s).arcSplit (act r.M y,0) at hl
    rw [h.high_split] at hl
    have hy : y.2<0 := by
      simp [act,M] at hx
      exact neg_of_mul_neg_right hx (inv_pos.mpr h.toOk.ap).le
    have hu : ang a.f y=0 := by
      change wedge _ (hom _ _ 0)=0 at hs'
      rw [hb.boundary,act_wedge] at hs'
      exact (mul_eq_zero.mp hs').resolve_left hb.nonsingular
    rw [wedge_flip,neg_lt_zero,hb.boundary,h.back_high,act_wedge,h.high_turn]
    exact mul_pos h.toOk.direct (mul_pos (mul_pos (mul_pos h.root.posK
      (sq_pos_of_ne_zero (h.end_ne s hs y hy hu))) (pos_of_mul_pos_right hl h.toOk.dp.le))
      (mul_pos_of_neg_of_neg (neg_neg_of_pos (h.toOk.up h.hc hh)) hy))
  apply h.root.east_earlier he ht
  rw [←hp] at hA
  have hY := present_push hb.inverse hA
  rw [act_add,inv_act _ _ hb.nonsingular,add_neg_cancel_right] at hY
  exact hY
end Chambers.Skies.Trim.Full
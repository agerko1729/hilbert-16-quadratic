import FlankPack261
import OvalZoom261
open Set
noncomputable section
namespace Chambers.Tests.Split
open Chambers.Affine Fence.Fact
open Offset (Raw)
variable {p : Raw} {m n : Plane}
theorem far (h : Split p m n) (he : p.q≠ -1)
    (w : (chart p).BothRoots) (hu : 0<w.params.U) :
    ∃ z:Plane,vel p.make z=0 ∧ 0<z.2 ∧ z.2<w.r := by
  have hp := Both.regular w (.inl h.q) he
  obtain ⟨x,hx,hz⟩ := ChamberInputs.Other.small hp h.q hu
  have ht : 0<w.params.R 1 := (div_pos_iff_of_pos_right (sub_pos.mpr hp.1)).mp hu
  have hx' := hx.2.lt_of_ne (fun he => ht.ne' (he ▸ hz))
  obtain ⟨z,hh⟩ := w.change.map.surjective (ChamberInputs.Other.point w.params x)
  have hv := w.change.symm.equilibrium (hh.symm ▸ ChamberInputs.Other.zero hx.1 hz)
  change (chart p).field.eval (w.change.map.symm (w.change.map z))=0 at hv
  rw [Homeomorph.symm_apply_apply,←Tests.spec,field_eval] at hv
  have hk := congrArg Prod.snd hh
  rw [w.ordinate] at hk
  change z.2/w.r=x at hk
  exact ⟨z,hv,(div_pos_iff_of_pos_right w.hr).mp (hk.symm ▸ hx.1),
    (div_lt_one w.hr).mp (hk.symm ▸ hx')⟩

theorem unit (h : Split p m n) (he : p.q≠ -1) (hf : p.make∈U) (hn : sizes p.make m=(2,2)) :
    ∃ (v:Raw) (r s:Plane),Split v r s ∧ v.q≠ -1 ∧ |v.g|=1 ∧ r.2=1 ∧
      JoinedIn U p.make v.make ∧ sizes v.make r=(2,2) := by
  let a := m.2/|p.g|
  let b := m.2⁻¹
  have hg := right_ne_zero_of_mul h.polar.ne'
  have hv := h.high.ne'
  have ha : 0<a := div_pos h.high (abs_pos.mpr hg)
  have hb : 0<b := inv_pos.mpr h.high
  let v := dilate p a b
  let r := zoom a b m
  let s := zoom a b n
  have hr : r.2=1 := inv_mul_cancel₀ hv
  have hs : s.2<0 := mul_neg_of_pos_of_neg hb h.low
  have hj := joined_scale hf ha
  have hj' := hj.trans ((dilate_spec ha.ne' hb.ne').joined (by rw [axes_det];exact mul_pos ha hb) hj.target_mem)
  have hk : sizes v.make r=(2,2) := (dilate_size ha.ne' hb.ne' m).symm.trans hn
  have hc : Strong v := by
    refine ⟨.inl h.q,?_,he,left_ne_zero_of_mul h.polar.ne',mul_ne_zero (div_ne_zero ha.ne' hb.ne') h.west.ne⟩
    change (a/b*p.B)^2+4*(1-p.q)*((a/b)^2*p.C)<0
    linarith only [mul_neg_of_pos_of_neg (sq_pos_of_pos (div_pos ha hb)) h.gap]
  refine ⟨v,r,s,?_,he,?_,hr,hj',hk⟩
  · have hh : 0<r.2 := hr.symm ▸ zero_lt_one
    refine hc.split hh ?_ (fun e => (hs.trans hh).ne (congrArg Prod.snd e))
      ((dilate_zero ha.ne' hb.ne' _).mpr h.bot) ?_ (congrArg Prod.snd hk)
    · rw [show r=zoom a b m from rfl,show v=dilate p a b from rfl,dilate_tr hb.ne']
      exact mul_neg_of_pos_of_neg ha h.sink
    rw [show s=zoom a b n from rfl,show v=dilate p a b from rfl,dilate_det hb.ne']
    exact mul_pos (sq_pos_of_pos ha) h.dn
  change |a*b*p.g|=1
  rw [abs_mul,abs_of_pos (mul_pos ha hb)]
  unfold a b
  field_simp
end Chambers.Tests.Split
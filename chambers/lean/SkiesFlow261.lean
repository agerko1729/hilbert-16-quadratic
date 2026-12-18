import SkiesCenter261

/-! Transport of simultaneous occupation along the first wall. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Wheel Skies
variable {w t : Data} (h : w.Roots) (g : t.Roots)

theorem unpush {M : Matrix2} {u m : Plane} {a b : Coeff}
    (hf : Pushes M u a b) (hb : act M m+u=0) (hm : Tests.Present (field b) 0) :
    Tests.Present (field a) m := by
  rw [←hb] at hm
  have hh := present_push hf.inverse hm
  simpa [act_add,inv_act _ _ hf.nonsingular,add_assoc] using hh

include h
theorem weak_west (hd : w.d=0) : w.Left := .inl (by rw [field_trace,h.west_sign,hd,zero_div])
theorem weak_east (hd : w.U₂ w.v=0) : w.Right := .inl (by rw [field_trace,h.east_sign,hd,zero_div])

include g
theorem slide_east (hl : w.d=0) (hu : t.d=0) (hp : w.A≤t.A)
    (hE : t.Est=w.Est) (hr : w.Right) (hd : 0<w.U₂ w.v) (ht : 0≤t.U₂ t.v) : t.Right := by
  rcases ht.eq_or_lt with he|ht
  · exact g.weak_east he.symm
  have ha : tr w.f w.r ≠ 0 := by rw [h.east_sign];exact (div_pos hd h.v).ne'
  obtain ⟨K,hk,hc⟩ := hr.resolve_left (by rw [field_trace];exact ha)
  have hk' : Binest.Circle w.f w.r K := ⟨hk,hc,h.zn.2.2⟩
  have hL := hk'.push (h.ePush hl)
  rw [w.eat] at hL
  have hf := g.ePush hu
  rw [hE] at hf
  have hs := simple_push hf g.regular_roots
  have hi := mt hf.inverse.infinity g.chart.infty.1
  have ho := (hf.eigenvalues t.r).1
  rw [t.eat,g.east_sign] at ho
  exact unpush hf t.eat (h.eg.continue_in hp hL ((div_pos ht g.v).trans_eq ho.symm)
    (Zeros.finite (leading_of_good_infinity hi) hs) (h.eside hk'))

theorem slide_west (hl : w.U₂ w.v=0) (hu : t.U₂ t.v=0) (hp : w.v≤t.v)
    (hE : t.Wst=w.Wst) (hr : w.Left) (hd : w.d<0) (ht : t.d≤0) : t.Left := by
  rcases ht.eq_or_lt with he|ht
  · exact g.weak_west he
  have ha : tr w.f w.p ≠ 0 := by rw [h.west_sign];exact (div_neg_of_neg_of_pos hd h.posA).ne
  obtain ⟨K,hk,hc⟩ := hr.resolve_left (by rw [field_trace];exact ha)
  have hk' : Binest.Circle w.f w.p K := ⟨hk,hc,h.zn.1⟩
  have hL := hk'.rev.push (h.wPush hl)
  rw [w.wat] at hL
  have hf := g.wPush hu
  rw [hE] at hf
  have hs := simple_push hf (simple_rev g.regular_roots)
  have hi := mt hf.inverse.infinity (Node.neg_infinity g.chart.infty.1)
  have ho := (hf.eigenvalues t.p).1
  rw [t.wat,Node.neg_tr,g.west_sign] at ho
  have hh := unpush hf t.wat (h.wg.continue_in hp hL ((neg_pos.mpr (div_neg_of_neg_of_pos ht g.posA)).trans_eq ho.symm)
    (Zeros.finite (leading_of_good_infinity hi) hs) (h.wside hk'))
  simpa only [Left,neg_neg] using present_rev hh

end Chambers.Trine.Data.Roots
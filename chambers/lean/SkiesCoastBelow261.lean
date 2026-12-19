import SkiesCoastAbove261
open Set
noncomputable section
namespace Chambers.Skies.Median.Pole
open Chambers.Affine Trine
variable {w:Data} (p:Pole w) (h:w.Roots)
include h
theorem below_order (ht:Turns w) (ho:p.σ= -1) (hd:(lo w).δ<0):
    0<p.g ∧ p.Y w.A<p.Y w.B ∧ p.Y w.B<p.Y (-w.v) ∧ p.Y (-w.v)<0 ∧ 0<p.Y w.C:=by
  obtain ⟨hb,hc⟩:=p.below_center h ht ho hd
  have hj:=p.join h;rw [ho,neg_one_mul,neg_pos] at hj
  have hv:=neg_neg_of_pos h.v
  have hz:=hc.trans (mul_neg_of_neg_of_pos hv h.hC)
  have hl:0<w.k*w.A*w.B+p.j:=by
    apply pos_of_mul_neg_left _ hz.le
    rw [add_mul,p.prod]
    unfold area;linarith only [mul_lt_mul_of_pos_left hc (mul_pos (mul_pos h.posK h.posA) h.posB)]
  have hr:w.k*w.A*w.C+p.j<0:=by
    apply neg_of_mul_pos_left _ hz.le
    rw [add_mul,p.prod]
    unfold area;linarith only [mul_lt_mul_of_pos_left hb (mul_pos (mul_pos h.posK h.posA) h.hC)]
  have h₁:p.X w.A<p.X w.B:=by
    apply sub_neg.mp;apply neg_of_mul_neg_left _ (mul_pos h.posA h.posB).le
    rw [p.diffX h.posA.ne' h.posB.ne']
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h.hA) hl
  have h₂:p.X w.C<p.X w.B:=by
    apply sub_pos.mp;apply pos_of_mul_pos_left _ (mul_pos h.posB h.hC).le
    rw [p.diffX h.posB.ne' h.hC.ne']
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h.hB)
      (by linarith only [hr,mul_lt_mul_of_pos_left h.hA (mul_pos h.posK h.hC)])
  have h₃:p.X w.B<p.X (-w.v):=by
    apply sub_pos.mp;apply pos_of_mul_neg_left _ (mul_neg_of_neg_of_pos hv h.posB).le
    rw [p.diffX hv.ne h.posB.ne']
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (hv.trans h.posB))
      (add_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.posK hv) h.posB) hj)
  have h₄:p.Y w.A<p.Y w.B:=by
    apply sub_neg.mp;apply neg_of_mul_neg_left _ (mul_pos h.posA h.posB).le
    rw [p.diffY h.posA.ne' h.posB.ne',ho,neg_one_mul]
    exact mul_neg_of_pos_of_neg (neg_pos.mpr (sub_neg.mpr h.hA)) (sub_neg.mpr (hz.trans (mul_pos h.posA h.posB)))
  have h₅:p.Y w.B<p.Y (-w.v):=by
    apply sub_pos.mp;apply pos_of_mul_neg_left _ (mul_neg_of_neg_of_pos hv h.posB).le
    rw [p.diffY hv.ne h.posB.ne',ho,neg_one_mul]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr (hv.trans h.posB))) (sub_pos.mpr hb)
  have h₆:p.Y (-w.v)<p.Y w.C:=by
    apply sub_neg.mp;apply neg_of_mul_pos_left _ (mul_neg_of_neg_of_pos hv h.hC).le
    rw [p.diffY hv.ne h.hC.ne',ho,neg_one_mul]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr (hv.trans h.hC))) (sub_neg.mpr hc)
  obtain ⟨_,hn,hq⟩:=p.opposite_sign h h₁ (by simpa [ho] using h₂) (by simpa [ho] using h₄)
    ((h₄.trans h₅).trans h₆) (h₅.trans h₆)
  rw [ho,neg_one_mul,neg_lt_zero] at hq
  have hh:p.Y (-w.v)<0:=by
    apply neg_of_mul_neg_right _ (sub_pos.mpr h₃).le
    linarith only [(p.equal_all h).2.1,(p.equal_all h).2.2.2,mul_pos hq (sub_pos.mpr h₅)]
  exact ⟨neg_lt_zero.mp ((p.equal_all h).2.1 ▸ mul_neg_of_pos_of_neg hq (h₅.trans hh)),h₄,h₅,hh,hn⟩
end Chambers.Skies.Median.Pole
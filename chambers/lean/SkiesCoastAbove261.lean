import SkiesCoastOffset261
open Set
noncomputable section
namespace Chambers.Skies.Median.Pole
open Chambers.Affine Trine
variable {w:Data} (p:Pole w) (h:w.Roots)
private theorem flip_sign {b s t x y z:ℝ}
    (h₁:0<s) (h₂:0<t) (h₃:0<x) (h₄:y<z) (ha:b*s=x*y)
    (hb:b*t= -z):y<0 ∧ 0<z:=by
  have hm:b<0:=by
    by_contra! h
    have he:=nonneg_of_mul_nonneg_right (ha ▸ mul_nonneg h h₁.le) h₃
    exact (neg_neg_of_pos (he.trans_lt h₄)).not_ge (hb ▸ mul_nonneg h h₂.le)
  exact ⟨neg_of_mul_neg_right (ha ▸ mul_neg_of_neg_of_pos hm h₁) h₃.le,neg_lt_zero.mp (hb ▸ mul_neg_of_neg_of_pos hm h₂)⟩
include h
theorem opposite_sign (hu:p.X w.A<p.X w.B) (hv:p.σ*p.X w.B<p.σ*p.X w.C)
    (hl:p.σ*p.Y w.B<p.σ*p.Y w.A) (hm:p.Y w.A<p.Y w.C) (hn:p.Y w.B<p.Y w.C):
    p.Y w.A<0 ∧ 0<p.Y w.C ∧ p.σ*p.X w.B<0:=by
  obtain ⟨hc,hb,ha,_⟩:=p.equal_all h
  have ht:p.σ*p.X w.B*(p.σ*p.Y w.A-p.σ*p.Y w.B)=(p.X w.B-p.X w.A)*p.Y w.A:=by
    linear_combination (p.X w.B*(p.Y w.A-p.Y w.B))*p.σsq+ha-hb
  have he:p.σ*p.X w.B*((p.Y w.C-p.Y w.B)/(p.σ*p.X w.C-p.σ*p.X w.B))= -p.Y w.C:=by
    rw [←mul_div_assoc,div_eq_iff (sub_pos.mpr hv).ne']
    linear_combination p.σ*(hc-hb)
  have hg:=div_pos (sub_pos.mpr hn) (sub_pos.mpr hv)
  obtain ⟨hi,hj⟩:=flip_sign (sub_pos.mpr hl) hg (sub_pos.mpr hu) hm ht he
  exact ⟨hi,hj,neg_of_mul_neg_left (he.trans_lt (neg_neg_of_pos hj)) hg.le⟩

theorem above_order (ht:Turns w) (ho:p.σ=1) (hd:0<(hi w).δ):
    p.g<0 ∧ p.Y (-w.v)<p.Y w.B ∧ p.Y w.B<p.Y w.A ∧ p.Y w.A<0 ∧ 0<p.Y w.C:=by
  obtain ⟨hc,hb⟩:=p.above_center h ht ho hd
  have hj:=p.join h;rw [ho,one_mul] at hj
  have hx {a b:ℝ} (ha:0<a) (he:a<b):p.X b<p.X a:=by
    apply sub_pos.mp;apply pos_of_mul_pos_left _ (mul_pos ha (ha.trans he)).le
    rw [p.diffX ha.ne' (ha.trans he).ne']
    exact mul_pos (sub_pos.mpr he) (add_pos (mul_pos (mul_pos h.posK ha) (ha.trans he)) hj)
  have hu:p.Y w.B<p.Y w.A:=by
    apply sub_pos.mp;apply pos_of_mul_pos_left _ (mul_pos h.posA h.posB).le
    rw [p.diffY h.posA.ne' h.posB.ne',ho,one_mul]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h.hA) (sub_neg.mpr hb)
  have hv:p.Y w.A<p.Y w.C:=by
    apply sub_neg.mp;apply neg_of_mul_neg_left _ (mul_pos h.posA h.hC).le
    rw [p.diffY h.posA.ne' h.hC.ne',ho,one_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (h.hB.trans h.hA)) (sub_pos.mpr hc)
  have ha:=hx h.posB h.hA
  obtain ⟨hm,hn,hq⟩:=p.opposite_sign h ha (by rw [ho,one_mul,one_mul];exact hx h.hC h.hB)
    (by rw [ho,one_mul,one_mul];exact hu) hv (hu.trans hv)
  rw [ho,one_mul] at hq
  refine ⟨neg_pos.mp ((p.equal_all h).2.1 ▸ mul_pos_of_neg_of_neg hq (hu.trans hm)),?_,hu,hm,hn⟩
  have hr:=neg_neg_of_pos h.v
  have he:=mul_neg_of_neg_of_pos hr h.posB
  apply sub_neg.mp;apply neg_of_mul_pos_left _ he.le
  rw [p.diffY hr.ne h.posB.ne',ho,one_mul]
  exact mul_pos (sub_pos.mpr (hr.trans h.posB)) (sub_pos.mpr (he.trans ((mul_pos h.posA h.hC).trans hc)))
end Chambers.Skies.Median.Pole
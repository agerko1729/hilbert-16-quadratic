import SpringOrder261
import SpringScore261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
theorem opens (he:vel p.make m=0) (hz:vel p.make z=0) (hy:0<m.2) (h:m.2<z.2)
    (hr:Ray p r) (hd:side p r z≤side p r m):0<lip r z:=by
  have ht:z.1-r*z.2≤m.1-r*m.2:=le_of_mul_le_mul_left (sub_le_sub_iff_right _ |>.mp hd) hr.2.2
  have hm:=congrArg Prod.snd he
  have hk:=congrArg Prod.snd hz
  simp [vel,hom,Raw.make] at hm hk
  have hu:0≤z.1+r*m.2:=by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
    nlinarith only [hm,hk,mul_le_mul_of_nonneg_right ht hy.le]
  unfold lip
  linarith only [mul_lt_mul_of_pos_left h hr.1,hu]
theorem sign_shift (h:Land f p M N m) (hp:0<Chambers.det p.make m) (hr:Ray p r)
    (hz:Hot p r z) (he:side p r z=0):0<p.B*(-cross p r N)*bend p r z:=by
  have ha:=h.family
  have hd:=split hr hz.zero
  rw [he,zero_mul,zero_add] at hd
  have hu:=center hr ha.leading.1 hd (mark h hr) h.zero hp h.nonneg
  rw [bend,he,mul_zero,zero_add]
  have hm:inside M N m.2:=by
    rcases h.nonneg.eq_or_lt with he|he
    · rw [(ha.hopf h.zero h.up he.symm).1];exact ha.active
    exact ha.center h.zero h.up he
  have hv:inside M N z.2:=ha.center hz.zero hz.y hz.heat
  rcases order h hz with hh|hh
  · have hs:=opens h.zero hz.zero h.up hh.1 hr (he.trans_le (mark h hr))
    have ht:cross p r z.2<0:=neg_of_mul_neg_left
      ((balance hr he).symm.trans_lt (mul_neg_of_pos_of_neg hr.2.2 hz.det)) hs.le
    apply mul_pos_of_neg_of_neg _ ht
    rcases mul_pos_iff.mp hh.2 with h₁|h₁
    · have hn:N<m.2:=sub_pos.mp (pos_of_mul_pos_left hm.2 h₁.2.le)
      exact mul_neg_of_pos_of_neg h₁.1 (neg_neg_of_pos (hu.trans (down hr hn)))
    have hn:z.2<N:=sub_neg.mp (neg_of_mul_pos_left hv.2 h₁.2.le)
    exact mul_neg_of_neg_of_pos h₁.1 (neg_pos.mpr ((down hr hn).trans ht))
  have ht:=hu.trans (down hr hh.1)
  have hf:=ha
  rcases hf with ⟨b,hb,rfl,rfl,rfl⟩|⟨b,hb,hk,rfl⟩
  · have he:0<gate (-1) (Rock.neg b).B b.A:=by change 0<1*(b.A- -1);linarith only [hb.pos]
    exact (hh.2.not_ge he.le).elim
  have he:(Rock.pos b).B<0:=neg_one_lt_zero
  have hn:N<m.2:=sub_pos.mp (pos_of_mul_pos_left hm.2 (pos_of_mul_neg_right hh.2 he.le).le)
  exact mul_pos (mul_pos_of_neg_of_neg he (neg_neg_of_pos (hu.trans (down hr hn)))) ht
end Slope
end Chambers.Rock.Spring
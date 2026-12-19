import SkiesMiddleGaps261
open Set
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Trine
variable {w:Data} (h:w.Roots)
include h
theorem central_bounds (ht:Turns w):w.m+(w.k-1)*w.A*w.C-w.k*w.B*w.v<0 ∧
    0<w.m-(w.k-1)*w.C*w.v+w.k*w.A*w.B:=by
  have hu:(w.U₁ w.C)^2<4*w.shapeQ:=by
    rw [←h.dq,←h.tq,mul_pow]
    simpa only [mul_left_comm] using mul_lt_mul_of_pos_left ht (sq_pos_of_pos h.hC)
  have bound (b c:ℝ) (hb:0<b) (hc:0<c) (he:w.shapeQ=b*c):
      -(b+c)<w.U₁ w.C ∧w.U₁ w.C<b+c:=by
    rw [he] at hu
    have hd:(w.U₁ w.C)^2<(b+c)^2:=by nlinarith only [hu,sq_nonneg (b-c)]
    exact abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) (add_pos hb hc).le).mp (by rwa [sq_abs]))
  have ha:=sub_pos.mpr (h.hB.trans h.hA);have hb:=sub_pos.mpr h.hB;have hc:=add_pos h.hC h.v
  have ht:=(bound _ _ (mul_pos h.hC ha) (mul_pos (mul_pos h.posK hb) hc) (by unfold Data.shapeQ;ring)).2
  have hs:=(bound _ _ (mul_pos h.hC hc) (mul_pos (mul_pos h.posK ha) hb) (by unfold Data.shapeQ;ring)).1
  unfold Data.U₁ Data.m Data.N at *
  constructor <;>linarith only [ht,hs]
namespace Pole
variable (p:Pole w)
theorem above_center (ht:Turns w) (ho:p.σ=1) (hd:0<(hi w).δ):
    w.A*w.C<p.z ∧ p.z<w.A*w.B:=by
  have hj:=p.join h
  rw [ho,one_mul] at hj
  have he (x:ℝ) (hx:0<x):0<(w.k-1)*x+p.j:=add_pos (mul_pos (sub_pos.mpr h.k) hx) hj
  have hc:=mul_pos h.posA h.hC;have hb:=mul_pos h.posA h.posB
  have hs:poly w (w.A*w.C)<0:=by
    rw [show poly w (w.A*w.C)=w.A*w.C*(w.m+(w.k-1)*w.A*w.C-w.k*w.B*w.v) by unfold poly area;ring]
    exact mul_neg_of_pos_of_neg hc (central_bounds h ht).1
  have hr:0<poly w (w.A*w.B):=by rw [poly_B];exact mul_pos hb hd
  rw [p.factor] at hs hr
  exact ⟨sub_neg.mp (neg_of_mul_neg_left hs (he _ hc).le),sub_pos.mp (pos_of_mul_pos_left hr (he _ hb).le)⟩
theorem below_center (ht:Turns w) (ho:p.σ= -1) (hd:(lo w).δ<0):
    -w.v*w.B<p.z ∧ p.z< -w.v*w.C:=by
  have hj:=p.join h
  rw [ho,neg_one_mul,neg_pos] at hj
  have he (x:ℝ) (hx:x<0):(w.k-1)*x+p.j<0:=add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h.k) hx) hj
  have hc:=mul_neg_of_neg_of_pos (neg_neg_of_pos h.v) h.hC
  have hb:=mul_neg_of_neg_of_pos (neg_neg_of_pos h.v) h.posB
  have hs:poly w (-w.v*w.C)<0:=by
    rw [show poly w (-w.v*w.C)= -w.v*w.C*(w.m-(w.k-1)*w.C*w.v+w.k*w.A*w.B) by unfold poly area;ring]
    exact mul_neg_of_neg_of_pos hc (central_bounds h ht).2
  have hr:0<poly w (-w.v*w.B):=by rw [poly_W];exact mul_pos_of_neg_of_neg hb hd
  rw [p.factor] at hs hr
  exact ⟨sub_neg.mp (neg_of_mul_pos_left hr (he _ hb).le),sub_pos.mp (pos_of_mul_neg_left hs (he _ hc).le)⟩
end Pole
end Chambers.Skies.Median
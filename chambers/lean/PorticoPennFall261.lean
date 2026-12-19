import PorticoPenn261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Penn
open Data (a b c d H R P score two)
variable {u z:Data} {r s K J l:ℝ}
def gain (u:Data) (l r t:ℝ):=3*a u*(t-l)*(l-r)^2-l^2-l*(r+t)+3*r*t
lemma broad (h:Data.Split u l r) (hl:l≠0) (he:R u l=0) (hr:R u r<0):
    0<a u*(l-r)^2+l+r:=by
  have hi:(l-r)*(a u*(l-r)^2+l+r)=2*l^2*R u r:=by
    unfold R at he ⊢;rw [h.b_eq] at he ⊢;linear_combination -2*r^2*he
  apply pos_of_mul_neg_right _ (sub_nonpos.mpr h.1.le)
  rw [hi];exact mul_neg_of_pos_of_neg (by positivity) hr
lemma span (h:Data.Split u l r) (he:R u l=0) (hv:H u t=0) (hn:t≠l):
    a u*(2*l^2*r*t-2*l^2*t^2+l^2+l*r-3*l*t+r*t)= -l-t:=by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  unfold H P R at hv;unfold R at he
  rw [h.c_eq,h.b_eq] at hv
  rw [h.b_eq] at he
  linear_combination 2*t^2*he-2*l^2*hv
lemma push (h:Data.Split u l r) (ha:0<a u) (hl:l<0) (hr:0<r)
    (he:R u l=0) (hk:R u r<0) (hv:H u t=0) (hn:t≠l):
    0<(t-l)*gain u l r t:=by
  rcases lt_or_gt_of_ne hn with ht|ht
  · apply mul_pos_of_neg_of_neg (sub_neg.mpr ht)
    have h₁:=mul_neg_of_neg_of_pos (show 3*t-l<0 by linarith only [ht,hl]) hr
    have h₂:=mul_pos_of_neg_of_neg hl (add_neg hl (ht.trans hl))
    have h₃:=mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg ha (sub_neg.mpr ht)).le (sq_nonneg (l-r))
    unfold gain;linarith only [h₁,h₂,h₃]
  apply mul_pos (sub_pos.mpr ht)
  have hq (hg:l+r-2*t≤0):0<gain u l r t:=by
    have hh:=mul_pos (sub_pos.mpr ht) (broad h hl.ne he hk)
    unfold gain;linarith only [hh,mul_nonneg_of_nonpos_of_nonpos hl.le hg]
  rcases lt_or_ge t 0 with hi|hi
  · apply hq
    have hh:0<l*(l+r-3*t):=by
      apply pos_of_mul_pos_right _ ha.le
      have hh':=span h he hv hn
      have hv':=mul_neg_of_pos_of_neg hr hi
      have hv'':=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) (show r*t-t^2≤0 by linarith only [hv',sq_nonneg t])
      linarith only [hh',hl,hi,mul_nonpos_of_nonneg_of_nonpos ha.le hv'',mul_neg_of_pos_of_neg ha hv']
    linarith only [hi,neg_of_mul_pos_right hh hl.le]
  rcases le_or_gt (l+r-2*t) 0 with hh|hh
  · exact hq hh
  have h₁:=mul_neg_of_neg_of_pos hl (show 0<l+r+t by linarith only [hi,hh])
  have h₂:=mul_nonneg (mul_pos ha (sub_pos.mpr ht)).le (sq_nonneg (l-r))
  unfold gain;linarith only [h₁,h₂,mul_nonneg hr.le hi]
set_option maxHeartbeats 1500000 in
lemma driven (h:Data.Split u l r) (ha:0<a u) (hl:l<0) (hr:0<r)
    (he:R u l=0) (hk:R u r<0) (hv:H u t=0) (hn:t≠l) (hs:0<s)
    (hd:dp u (s • two u r t) l y=0):0<dr u (s • two u r t) l y:=by
  have hh:l*dr u (s • two u r t) l y= -s*(t-l)*gain u l r t:=by
    apply mul_left_cancel₀ (mul_ne_zero ha.ne' (sub_ne_zero.mpr h.1.ne))
    simp only [dr,dp,R,P,two,gain,a,b,c,d,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he hd ⊢
    have hc:=h.c_eq;have hb:=h.b_eq;unfold a b c at *
    rw [hb] at he;rw [hb,hc] at hd ⊢
    linear_combination l*(2*u.2.2*l-2*u.1.1)*hd+2*s*u.1.1*(l-r)*(l^2*r-4*l*r*t-l*t^2+3*r*t^2)*he
  apply pos_of_mul_neg_right _ hl.le
  rw [hh,mul_assoc]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (push h ha hl hr he hk hv hn)
end Penn
end Chambers.Portico

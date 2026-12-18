import BautinExchange261

/-! Explicit positive outer direction for the canonical
fields with T negative, and its inverse parametrization. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
open BautinBands (T)
variable {a : Plane} {r s u : ℝ}

def amp (r s u : ℝ) := ((3+4*u)/5-r^2)/(s*(r^2+1)^2)
def basisPoint (r s u : ℝ) : Plane :=
  ((5*r*s+s*amp r s u*(r^2-1)-u)/(2*r*s),amp r s u)

structure Outer (r s u : ℝ) : Prop where
  rpos : 0<r
  spos : 0<s
  big : 1/2<u
  norm : 1+3*u=5*r*s
  gap : 3+4*u<5*r^2

theorem T_eq (a : Plane) (r : ℝ) :
    2*r*T a.1 a.2= -a.2*G a r + (a.2*r-(a.1-1))*(V a r-r) := by
  unfold T G V;ring

namespace Outer
variable (h : Outer r s u)
include h

theorem bneg : amp r s u<0 := by
  have hs := h.spos
  exact div_neg_of_neg_of_pos (by linarith [h.gap]) (by positivity)

theorem components :
    V (basisPoint r s u) r*s=u ∧ G (basisPoint r s u) r=0 ∧
      T (basisPoint r s u).1 (basisPoint r s u).2<0 := by
  have hr := h.rpos
  have hs := h.spos
  let a := basisPoint r s u
  have hb : s*(r^2+1)^2*a.2=(3+4*u)/5-r^2 := mul_div_cancel₀ _ (by positivity)
  have ha : 2*r*s*a.1=5*r*s+s*a.2*(r^2-1)-u := mul_div_cancel₀ _ (by positivity)
  have hV : V a r*s=u := by unfold V;linarith only [ha]
  have hG : G a r=0 := by
    apply mul_left_cancel₀ (show 2*r*s≠0 by positivity)
    unfold G
    linear_combination (1-3*r^2)*ha-hb+(r^2-3/5)*h.norm
  refine ⟨hV,hG,?_⟩
  have ht : 0<V a r-r := by
    apply pos_of_mul_pos_left _ hs.le
    linarith only [hV,h.norm,h.big]
  have hv : a.2*r-(a.1-1)<0 := by
    apply neg_of_mul_neg_right _ (show 0≤2*r*s by positivity)
    have hneg := mul_neg_of_neg_of_pos (show a.2<0 from h.bneg) (show 0<s*(r^2+1) by positivity)
    linarith only [hneg,ha,h.norm,h.big]
  change T a.1 a.2<0
  apply neg_of_mul_neg_right _ (show 0≤2*r by positivity)
  rw [T_eq,hG,mul_zero,zero_add]
  exact mul_neg_of_neg_of_pos hv ht

theorem push : Pushes (matrix r s) 0 (horizontal u (-s)) (F (basisPoint r s u)) :=
  oriented h.spos.ne' h.components.2.1 (by linarith only [h.components.1]) h.norm

theorem horizontal_data : Horizontal u (-s) := by
  refine ⟨by linarith [h.big],by linarith [h.big],by linarith [h.big],neg_ne_zero.mpr h.spos.ne',?_⟩
  rw [h.norm]
  linarith only [mul_lt_mul_of_pos_right h.gap (sq_pos_of_pos h.spos)]

end Outer

private theorem larger_root (ha : 1<a.1) (hb : a.2<0) : ∃ r>0,G a r=0 ∧ dG a r<0 := by
  let B := 2+(|5-3*a.1| -3*a.2+(a.1-1))/(-a.2)
  have hn := neg_pos.mpr hb
  have hd := sub_pos.mpr ha
  have hB : 1<B := by
    have he : 0< |5-3*a.1| -3*a.2+(a.1-1) := by linarith [abs_nonneg (5-3*a.1)]
    unfold B;linarith [div_pos he hn]
  have hu : G a B<0 := by
    have he : B*(-a.2)=2*(-a.2)+|5-3*a.1| -3*a.2+(a.1-1) := by
      unfold B;have := hb.ne;field_simp;ring
    have hm := mul_le_mul_of_nonneg_right (le_abs_self (5-3*a.1)) (sq_nonneg B)
    have hp := mul_lt_mul_of_pos_left (show B<B^2 by nlinarith) hn
    have hl := mul_le_mul_of_nonneg_left (show 1≤B^2 by nlinarith) hd.le
    have hh := mul_pos hn (show 0<B^2 by positivity)
    unfold G
    linarith only [congrArg (· * B^2) he,hm,hp,hl,hh]
  have hc : Continuous (G a) := by unfold G;fun_prop
  have hv : 0<G a 0 := by simp [G,ha]
  obtain ⟨r,hr,hg⟩ := intermediate_value_Ioo' (show 0≤B by linarith) hc.continuousOn ⟨hu,hv⟩
  refine ⟨r,hr.1,hg,?_⟩
  apply neg_of_mul_neg_right _ hr.1.le
  unfold G dG at *
  linarith only [hg,mul_neg_of_neg_of_pos hb hr.1,mul_neg_of_neg_of_pos hb (pow_pos hr.1 3),ha]

theorem outer_point (hb : a.2<0) (ht : T a.1 a.2<0) : ∃ r s u, Outer r s u ∧ basisPoint r s u=a := by
  have ha : 1<a.1 := by
    unfold T at ht
    nlinarith only [ht,sq_nonneg a.2,sq_nonneg (a.1-1)]
  obtain ⟨r,hr,hg,hd⟩ := larger_root ha hb
  let s := -1/dG a r
  have hs : 0<s := div_pos_of_neg_of_neg (by norm_num) hd
  let u := s*V a r
  have he : s*dG a r= -1 := div_mul_cancel₀ _ hd.ne
  have hn : 1+3*u=5*r*s := by unfold u V dG at *;linear_combination he
  have hbig : 1/2<u := by
    have hh : 2*r*T a.1 a.2<0 := mul_neg_of_pos_of_neg (by positivity) ht
    rw [T_eq,hg,mul_zero,zero_add] at hh
    have hv : a.2*r-(a.1-1)<0 := by linarith [mul_neg_of_neg_of_pos hb hr]
    have hl := ((mul_neg_iff.mp hh).resolve_left fun h => hv.not_gt h.1).2
    have hw := mul_pos hs hl
    linarith only [hw,hn,show u=s*V a r from rfl]
  have hA : 2*r*s*a.1=5*r*s+s*a.2*(r^2-1)-u := by unfold u V;ring
  have hB : s*(r^2+1)^2*a.2=(3+4*u)/5-r^2 := by
    unfold G at hg
    linear_combination (1-3*r^2)*hA - 2*r*s*hg + (r^2-3/5)*hn
  have hgap : 3+4*u<5*r^2 := by
    linarith only [hB,mul_neg_of_pos_of_neg (show 0<s*(r^2+1)^2 by positivity) hb]
  refine ⟨r,s,u,⟨hr,hs,hbig,hn,hgap⟩,?_⟩
  have he : amp r s u=a.2 := (div_eq_iff (by positivity)).mpr (by linarith only [hB])
  unfold basisPoint
  rw [he,←hA,mul_div_cancel_left₀ _ (show 2*r*s≠0 by positivity)]
end Chambers.Bautin

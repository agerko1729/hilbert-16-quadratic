import HingeCover261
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
namespace South
variable {u w:Plane} {k:ℝ}
theorem apart (hx:wing p z x<0) (hy:wing p z y<0) (ht:0≤wing p z t) (hz:0≤z.2):
    0<(t-x)*(t-y):=by
  wlog H:x≤y generalizing x y
  · rw [mul_comm];exact this hy hx (le_of_not_ge H)
  rcases lt_or_ge t x with hh|hh
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hh) (sub_neg.mpr (hh.trans_le H))
  rcases lt_or_ge y t with hk|hk
  · exact mul_pos (sub_pos.mpr (H.trans_lt hk)) (sub_pos.mpr hk)
  have hl:x<y:=lt_of_le_of_ne H (by rintro rfl;exact ht.not_gt ((le_antisymm hh hk) ▸ hx))
  have he:(y-x)*wing p z t=(y-t)*wing p z x+(t-x)*wing p z y-(y-x)*z.2*(t-x)*(y-t):=by
    simp [wing,Affine.wedge,act,jac,Raw.make];ring
  have hp:0≤(y-x)*z.2*(t-x)*(y-t):=by positivity
  rcases lt_or_eq_of_le hh with hh|rfl
  · linarith only [he,hp,mul_nonneg (sub_nonneg.mpr hl.le) ht,mul_neg_of_pos_of_neg (sub_pos.mpr hh) hy,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk) hx.le]
  exact (hx.not_ge ht).elim
theorem single (hq:p.q<0) (hc:0<p.C) (hr:Ray p r)
    (hz:0≤z.2) (ha:0≤wing p z r) (hb:0≤wing p z (other p r))
    (hx:cubic p z x=0) (hy:cubic p z y=0)
    (hs:wing p z x<0) (ht:wing p z y<0):x=y:=by
  by_contra hn
  let k:=other p r
  have hk:E p k:=other_eq hq hr
  have hq':k<r:=(negative hq hc hr).trans hr.1
  have hw:(k-x)*(k-y)*bar p z x y k=k*wing p z k:=(divide hn hx hy).symm.trans (barrier hk)
  have hu:(r-x)*(r-y)*bar p z x y r=r*wing p z r:=(divide hn hx hy).symm.trans (barrier hr.2.1)
  have hv:bar p z x y k≤0:=nonpos_of_mul_nonpos_right
    (hw.trans_le (mul_nonpos_of_nonpos_of_nonneg (negative hq hc hr).le hb)) (apart hs ht hb hz)
  have hl:0≤bar p z x y r:=nonneg_of_mul_nonneg_right
    (le_of_le_of_eq (mul_nonneg hr.1.le ha) hu.symm) (apart hs ht ha hz)
  rcases hz.eq_or_lt with he|he
  swap
  · unfold bar at hv hl
    linarith only [hv,hl,mul_lt_mul_of_neg_left hq' (mul_neg_of_neg_of_pos hq he)]
  have h:bar p z x y k=bar p z x y r:=by simp [bar,←he]
  have h₁:bar p z x y k=0:=le_antisymm hv (h.symm ▸ hl)
  rw [h₁,mul_zero] at hw
  rw [←h,h₁,mul_zero] at hu
  have a:= (mul_eq_zero.mp hw.symm).resolve_left (negative hq hc hr).ne
  have b:= (mul_eq_zero.mp hu.symm).resolve_left hr.1.ne'
  have c:(r-k)*wing p z x=(x-k)*wing p z r+(r-x)*wing p z k:=by
    simp [wing,Affine.wedge,act,jac,Raw.make,←he];ring
  rw [a,b,mul_zero,mul_zero,add_zero] at c
  exact (mul_neg_of_pos_of_neg (sub_pos.mpr hq') hs).ne c

end South
end Slope
end Chambers.Rock.Spring

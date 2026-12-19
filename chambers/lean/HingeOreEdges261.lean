import HingeOre261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}

theorem high (A B D W x:ℝ):∃y,x≤y ∧ 0<wing A B D W y:=by
  let y:=max x (max 1 (max (D+1) (2+A-W+|B|)))
  have hy:1≤y:=(le_max_left ..).trans (le_max_right ..)
  have hl:max (D+1) (2+A-W+|B|)≤y:=(le_max_right ..).trans (le_max_right ..)
  have he:=mul_le_mul_of_nonneg_right ((le_max_left ..).trans hl) (zero_le_one.trans hy)
  have hh:1+|B|≤slot A D y+W:=by unfold slot;linarith only [he,(le_max_right ..).trans hl]
  refine ⟨y,le_max_left ..,?_⟩
  have ht:=mul_le_mul hy hh (by positivity) (zero_le_one.trans hy)
  unfold wing;linarith only [ht,neg_abs_le B]
theorem upper_edge (h:∀x,wing A B D W x=0→slot A D x<0)
    (hl:D≤2*r) (hr:slot A D r=0):0<W*r+B:=by
  by_contra! hn
  obtain ⟨y,hy,hw⟩:=high A B D W r
  have hc:Continuous (wing A B D W):=by unfold wing slot;fun_prop
  obtain ⟨x,hx,hh⟩:=intermediate_value_Icc hy hc.continuousOn
    (show (0:ℝ)∈Icc (wing A B D W r) _ from ⟨by simpa [wing,hr] using hn,hw.le⟩)
  have he:=h x hh
  unfold slot at he hr
  linarith only [he,hr,mul_nonneg (sub_nonneg.mpr hx.1) (by linarith only [hx.1,hl]:0≤x+r-D)]
theorem roots (ha:0<A) (D:ℝ):∃r s:ℝ,0<r ∧ 0<s ∧ D=r-s ∧ A=r*s-1:=by
  let u:=Real.sqrt (D^2+4*(1+A))
  have hh:u^2=D^2+4*(1+A):=Real.sq_sqrt (by positivity)
  have hu:0≤u:=Real.sqrt_nonneg _
  have hd:|D|<u:=by nlinarith only [hh,hu,ha,sq_abs D,abs_nonneg D]
  refine ⟨(u+D)/2,(u-D)/2,by linarith [neg_abs_le D],by linarith [le_abs_self D],by ring,?_⟩
  linarith only [hh]
theorem edges (ha:0<A):Aligned (F A B D W) pole ↔ 0<W ∧ 0<E A B D W:=by
  obtain ⟨r,s,hr,hs,hD,hA⟩:=roots ha D
  have he(x:ℝ):slot A D x=(x-r)*(x+s):=by rw [slot,hD,hA];ring
  have hh:E A B D W=(W*r+B)*(W*s-B):=by rw [E,hD,hA];ring
  rw [aligned,hh]
  constructor
  · intro h
    have ht:=upper_edge h (r:=r) (by linarith) (by simp [he])
    have hk (x:ℝ):slot A (-D) x=slot A D (-x):=by unfold slot;ring
    have hf (x:ℝ):wing A (-B) (-D) W x= -wing A B D W (-x):=by unfold wing;rw [hk];ring
    have hz:0<W*s-B:=upper_edge (B:= -B) (D:= -D) (A:=A)
      (by intro x hx;rw [hk];rw [hf,neg_eq_zero] at hx;exact h _ hx)
      (by linarith) (by simp [hk,he])
    exact ⟨pos_of_mul_pos_left (by linarith only [ht,hz]:0<W*(r+s)) (add_pos hr hs).le,mul_pos ht hz⟩
  rintro ⟨hw,hp⟩ x hx
  obtain ⟨ht,hz⟩:0<W*r+B ∧ 0<W*s-B:=(mul_pos_iff.mp hp).resolve_right (by
    rintro ⟨hp,hq⟩;linarith only [hp,hq,mul_pos hw (add_pos hr hs)])
  by_contra! hn
  unfold wing at hx
  rcases le_total r x with hu|hu
  · linarith only [ht,hx,mul_nonneg (hr.le.trans hu) hn,mul_le_mul_of_nonneg_left hu hw.le]
  by_cases hv:x≤ -s
  · linarith only [hz,hx,mul_nonpos_of_nonpos_of_nonneg (hv.trans (neg_nonpos.mpr hs.le)) hn,
      mul_le_mul_of_nonneg_left hv hw.le]
  have hl:x<r:=hu.lt_of_ne (by rintro rfl;rw [he,sub_self,zero_mul,mul_zero,zero_add] at hx;exact ht.ne' hx)
  rw [he] at hn
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr hl) (by linarith)).not_ge hn
theorem land:Land (F A B D W) ↔ Open A B D W:=by
  constructor
  · intro h
    obtain ⟨ha,hc⟩:=low.mp h.low
    obtain ⟨hw,he⟩:=(edges ha).mp h.hot.2.2.2
    exact ⟨ha,hc,by simpa only [heat] using h.hot.2.2.1,hw,he⟩
  intro h
  exact ⟨low.mpr ⟨h.pos,h.cut⟩,axis ..,(axis ..).2.1,by rw [loss];linarith [h.pos],
    by rw [heat];exact h.warm,(edges h.pos).mpr ⟨h.wide,h.edge⟩⟩

end Ore

end Chambers.Hinge

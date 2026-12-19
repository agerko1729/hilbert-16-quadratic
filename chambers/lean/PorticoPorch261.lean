import PorticoArch261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z w:Data} {s r:ℝ}
variable {A l:ℝ}
def porch:Data:=wall 1 0 1
lemma Visit.lower (h:Visit f (wall A l r)) (ha:0<A) (hl:0≤l) (hr:l<r):Visit f porch:=by
  apply h.walk
  intro t ht
  have hh:0≤mix l 0 t:=by unfold mix;rw [mul_zero,add_zero];exact mul_nonneg (sub_nonneg.mpr ht.2) hl
  have hi:mix l 0 t<mix r 1 t:=by
    have hv:=mix_pos (sub_pos.mpr hr) zero_lt_one ht
    unfold mix at hv ⊢;linarith only [hv]
  have hz:=mix_pos ha zero_lt_one ht
  exact ⟨hz,hi,mul_nonneg hh (hh.trans hi.le),add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hh (hh.trans_lt hi)) (mul_nonneg hz.le (sq_nonneg _))⟩
lemma Visit.from_lower (h:Visit f u) (hv:Colour u) (ha:0<a u) (hb:b u<0):Visit f porch:=by
  obtain ⟨l,r,hp⟩:=hv.1.split ha.ne'
  have hh:=hp.arch hv ha
  have hz:0≤l:=by
    by_contra! hn
    have hr:=nonpos_of_mul_nonneg_right hh.2.2.1 hn
    rw [hp.b_eq] at hb
    exact hb.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha.le) (add_nonpos hn.le hr))
  exact (h.foot hv ha hp).lower ha hz hp.1
lemma Visit.up (h:Visit f (wall A l r)) (hh:Arch A l r) (hr:r≤0):Visit f (wall A l 0):=by
  apply h.walk
  intro t ht
  rw [show mix A A t=A by unfold mix;ring,show mix l l t=l by unfold mix;ring]
  have hl:l<r:=hh.2.1
  have hj:r≤mix r 0 t:=by unfold mix;linarith only [mul_nonpos_of_nonneg_of_nonpos ht.1 hr]
  have hk:mix r 0 t≤0:=by unfold mix;linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hr]
  refine ⟨hh.1,hl.trans_le hj,mul_nonneg_of_nonpos_of_nonpos (hl.le.trans hr) hk,?_⟩
  have hi:(l-r)^2≤(l-mix r 0 t)^2:=by nlinarith only [hl,hj]
  linarith only [hh.2.2.2,hj,mul_le_mul_of_nonneg_left hi hh.1.le]
lemma Visit.enter (h:Visit f u) (hv:Glow u) (ha:0<a u) (hc:c u≤0):Visit f porch:=by
  let L:=fun s:ℝ=>(u.1,(c u-s,d u))
  have ht:Tendsto L (𝓝[>] 0) (𝓝 u):=by
    have hz:L 0=u:=by unfold L;rw [sub_zero]
    have hi:Continuous L:=by unfold L;fun_prop
    exact hz ▸ (hi.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,⟨hi,hh⟩,hg⟩:=((ht.eventually (h.near.and hv.near)).and eventually_mem_nhdsWithin).exists
  obtain ⟨v,hk,ho,hv₁,hv₂⟩:=hi.roll hh ha (show c u-t<0 from sub_neg.mpr (hc.trans_lt hg))
  exact hk.from_lower ho hv₁ hv₂
theorem Visit.warm (h:Visit f u) (hv:Glow u) (ha:0≤a u):Visit f porch:=by
  let L:=fun s:ℝ=>((a u+s,b u),u.2)
  have ht:Tendsto L (𝓝[>] 0) (𝓝 u):=by
    have hz:L 0=u:=by unfold L;rw [add_zero]
    have hi:Continuous L:=by unfold L;fun_prop
    exact hz ▸ (hi.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,⟨hi,hh⟩,hg⟩:=((ht.eventually (h.near.and hv.near)).and eventually_mem_nhdsWithin).exists
  let v:=L t
  have hu:0<a v:=add_pos_of_nonneg_of_pos ha hg
  rcases le_or_gt (c v) 0 with hc|hc
  · exact hi.enter hh hu hc
  have ho:Colour v:=⟨hh.1,hu.le,hc.le,hh.2.1⟩
  obtain ⟨l,r,hp⟩:=ho.1.split hu.ne'
  have hj:=hp.arch ho hu
  have hk:=hi.foot ho hu hp
  by_cases hl:0≤l
  · exact hk.lower hu hl hp.1
  have hr:=nonpos_of_mul_nonneg_right hj.2.2.1 (lt_of_not_ge hl)
  have he:=hk.up hj hr
  have hm:Arch (a v) l 0:=by
    refine ⟨hu,lt_of_not_ge hl,by simp,?_⟩
    have ht:(l-r)^2≤(l-0)^2:=by nlinarith only [hp.1,hr]
    linarith only [hj.2.2.2,hr,mul_le_mul_of_nonneg_left ht hu.le]
  exact he.enter hm.wall.glow hu (by change a v*l*0≤0;simp)
end Data
end Chambers.Portico

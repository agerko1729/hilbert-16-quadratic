import PorticoFlux261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Chart
variable (k:Chart f K) {z:ℝ→Plane} {u:ℝ→ℝ} (hz:History f K z u) (hl:Carrier f K)
variable {a b r:ℝ}
lemma power (hx:0<x) (hy:0<y) (h:x≠y) (hn:r≠0):0<r*(x-y)*(x^r-y^r):=by
  wlog he:y<x generalizing x y
  · have ht:=this hy hx h.symm ((le_of_not_gt he).lt_of_ne h)
    nlinarith only [ht]
  rcases lt_or_gt_of_ne hn with hu|hu
  · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hu (sub_pos.mpr he))
      (sub_neg.mpr (Real.rpow_lt_rpow_of_neg hy he hu))
  exact mul_pos (mul_pos hu (sub_pos.mpr he)) (sub_pos.mpr (Real.rpow_lt_rpow hy.le he hu))
include hl
theorem rising (h:k.Roots a b) (ha:0<a) (hb:b<0) (hp:p∈K) (hy:k.Y p≠1) (hv:k.V p≠0):
    0<k.derivative a b p:=by
  obtain ⟨h₁,_,h₂⟩:=k.inside hl h ha hb hp
  have h₃:k.edge a b p-(-k.gap a b p)=k.V p:=by unfold gap;ring
  have h₄:mass a b-1≠0:=by
    intro he
    have hh:=div_mul_cancel₀ (-b) ha.ne'
    change mass a b*a= -b at hh
    rw [sub_eq_zero.mp he,one_mul] at hh
    exact k.wind (by linarith only [hh,h.add])
  have h₅:=power h₂ (neg_pos.mpr h₁) (sub_ne_zero.mp (h₃.trans_ne hv)) h₄
  rw [h₃] at h₅
  exact mul_pos (mul_pos (mul_pos (add_pos one_pos (cmass ha hb)) (sq_pos_of_ne_zero k.activeT))
    (k.fpos (k.upper hl _ hp) hy)) h₅
lemma increase (h:k.Roots a b) (ha:0<a) (hb:b<0) (hp:p∈K):0≤k.derivative a b p:=by
  by_cases hy:k.Y p=1
  · simp [derivative,F,hy]
  by_cases hv:k.V p=0
  · simp [derivative,hv]
  exact (k.rising hl h ha hb hp hy hv).le
include k in
theorem impossible (hf:(zeros f).Finite):False:=by
  obtain ⟨a,b,ha,hb,h⟩:=k.roots
  obtain ⟨p,hp,hx,hy⟩:=k.right
  obtain ⟨w,hw,hm⟩:=hl.size.exists_isMinOn ⟨p,hp⟩ (k.cedge (a:=a) (b:=b)).continuousOn
  have hr:0<k.edge a b w:=(k.inside hl h ha hb hw).2.2
  let L:=k.flux a b (k.edge a b w)
  have hc:Continuous L:=k.cflux ha hb hr
  have ht (z u) (hz:History f K z u) (t:ℝ):HasDerivAt (L ∘ z) (u t*k.derivative a b (z t)) t:=
    k.rate_flux hz hl h ha hb hr t (hm (hz.path t))
  have hL (z u) (hz:History f K z u):Monotone (L ∘ z):=by
    apply monotone_of_deriv_nonneg (fun t=>(ht z u hz t).differentiableAt)
    intro t;rw [(ht z u hz t).deriv];exact mul_nonneg (hz.pos _).le (k.increase hl h ha hb (hz.path t))
  obtain ⟨z,u,hz,he⟩:=through hl hp
  have h₀:L ∘ z=fun _=>L p:=funext fun t=>fixed_value hl hf hc hL (hz.path t) hp
  have hv:0<k.V (z 0):=by rw [he,(k.at_one hy).2.2];exact hx
  obtain ⟨l,r,hr,hh⟩:=mem_nhds_iff_exists_Ioo_subset.mp ((k.cV.comp hz.cont).continuousAt.eventually_const_lt hv)
  obtain ⟨s,hs,hn⟩:=k.off hz (hr.1.trans hr.2)
  have hc:=ht z u hz s
  rw [h₀] at hc
  exact (mul_pos (hz.pos s) (k.rising hl h ha hb (hz.path s) hn (hh hs).ne')).ne' (hc.unique (hasDerivAt_const ..))
end Chart
end Chambers.Portico

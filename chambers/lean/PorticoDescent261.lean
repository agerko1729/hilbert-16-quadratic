import PorticoReach261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Ridge
open Data (P H R model score)
variable {u v A B k l:ℝ}
lemma descend (hu:0<u) (hv:u<v):∃U V:ℝ→ℝ,U 0=u ∧ V 0=v ∧ U u=0 ∧
    ∀t∈Icc 0 u,∃s,0<s ∧ 0≤U t ∧ 0<V t ∧ HasDerivAt U (-s*V t*(1+(U t)^2)) t ∧ HasDerivAt V (-s*U t*(1+(V t)^2)) t:=by
  let N:=(1+v^2)/(1+u^2)
  have hp:0<1+u^2:=by positivity
  have hN:1<N:=(lt_div_iff₀ hp).mpr (by nlinarith only [hu,hv])
  let U:=fun t:ℝ=>u-t
  let H:=fun t:ℝ=>N*(1+(U t)^2)-1
  let V:=fun t:ℝ=>Real.sqrt (H t)
  have h₀:U 0=u:=sub_zero _
  have h₁:V 0=v:=by
    have he:H 0=v^2:=by unfold H N;rw [h₀,div_mul_cancel₀ _ hp.ne'];ring
    unfold V;rw [he,Real.sqrt_sq (hu.trans hv).le]
  refine ⟨U,V,h₀,h₁,sub_self _,fun t ht=>?_⟩
  have hz:0<H t:=by unfold H;linarith only [hN,mul_nonneg (zero_lt_one.trans hN).le (sq_nonneg (U t))]
  have hV:0<V t:=Real.sqrt_pos.mpr hz
  have hh:(V t)^2=N*(1+(U t)^2)-1:=Real.sq_sqrt hz.le
  have hd:HasDerivAt U (-1) t:=(hasDerivAt_id' t).const_sub _
  let s:=1/(V t*(1+(U t)^2))
  have hn:0<1+(U t)^2:=by positivity
  refine ⟨s,by unfold s;positivity,sub_nonneg.mpr ht.2,hV,hd.congr_deriv (by unfold s;field_simp),?_⟩
  have hD:HasDerivAt H (N*(-2*U t)) t:=by
    apply ((((hd.fun_pow 2).const_add 1).const_mul N).sub_const 1).congr_deriv
    simp
  apply (hD.sqrt hz.ne').congr_deriv
  change N*(-2*U t)/(2*V t)= -s*U t*(1+(V t)^2)
  unfold s;rw [hh];field_simp;ring
lemma pursue (hu:0<u) (hv:0<v) (hh:u≠v) (hk:0<k) (hl:0<l):
    ∃T:Trail,∃y,0<y ∧ T.k=k ∧ T.l=l ∧ T.U 0=u ∧ T.V 0=v ∧ (T.U y=0 ∨ T.V y=0) ∧
      ∀t∈Icc 0 y,∃s,T.Step t s:=by
  rcases lt_or_gt_of_ne hh with h|h
  · obtain ⟨U,V,h₁,h₂,h₃,h₄⟩:=descend hu h
    refine ⟨⟨k,l,hk,hl,U,V⟩,u,hu,rfl,rfl,h₁,h₂,Or.inl h₃,fun t ht=>?_⟩
    obtain ⟨s,hs,hU,hV,hd,he⟩:=h₄ t ht
    exact ⟨s,hs,hU,hV.le,add_pos_of_nonneg_of_pos hU hV,hd,he⟩
  obtain ⟨V,U,h₂,h₁,h₃,h₄⟩:=descend hv h
  refine ⟨⟨k,l,hk,hl,U,V⟩,v,hv,rfl,rfl,h₁,h₂,Or.inr h₃,fun t ht=>?_⟩
  obtain ⟨s,hs,hV,hU,he,hd⟩:=h₄ t ht
  exact ⟨s,hs,hU.le,hV,add_pos_of_pos_of_nonneg hU hV,hd,he⟩
lemma across {w:Data} (h:Data.Three w x t y) (ha:w.a<0) (hc:0<w.c):x<0 ∧ 0<y:=by
  have hx:=neg_of_mul_pos_right h.2.2.2.1 ha.le
  have ht:=pos_of_mul_neg_right h.2.2.2.2.1 ha.le
  have hy:=neg_of_mul_pos_right h.2.2.2.2.2 ha.le
  have he (s:ℝ):t*P w s=s*P w t+(t-s)*w.c+w.a*t*s*(s-t):=by unfold P;ring
  constructor
  · by_contra! hh
    have hu:=hh.trans_lt h.1
    have hi:=mul_neg_of_pos_of_neg hu hx
    rw [he] at hi
    exact hi.not_ge (add_nonneg (add_nonneg (mul_nonneg hh ht.le) (mul_nonneg (sub_nonneg.mpr h.1.le) hc.le))
      (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha.le hu.le) hh)
      (sub_nonpos.mpr h.1.le)))
  by_contra! hh
  have hu:=h.2.1.trans_le hh
  have hi:=mul_pos_of_neg_of_neg hu hy
  rw [he] at hi
  exact hi.not_ge (add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hh ht.le) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2.1.le) hc.le))
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos ha.le hu.le) hh)
    (sub_nonneg.mpr h.2.1.le)))
lemma port {w:Data} (h:Data.Three w x t y) (ha:w.a<0) (hc:0<w.c) (he:x+y≠0) (ho:Data.Open w):
    ∃T:Trail,∃s,T.Along 0 s ∧ T.here 0=w ∧ (T.here s).a=0:=by
  obtain ⟨hx,hy⟩:=across h ha hc
  have nx:=hx.ne
  let u:= -1/x
  let v:=1/y
  let A:=w.a*x*y
  let B:=A*t
  have hu:0<u:=div_pos_of_neg_of_neg (by norm_num) hx
  have hv:0<v:=one_div_pos.mpr hy
  have hA:0<A:=mul_pos (mul_pos_of_neg_of_neg ha hx) hy
  have hn:u≠v:=by intro hg;apply he;unfold u v at hg;field_simp at hg;linarith only [hg]
  have hh:box u v A B=w:=by
    trans Data.radial w.a x t y
    · unfold Data.radial box B A u v;ext <;>dsimp <;>field_simp <;>ring
    exact h.2.2.1.symm
  have hl:left u v A B= -u*P w x:=by
    rw [←hh];unfold left P box Data.a Data.b Data.c u;field_simp;ring
  have hr:right u v A B= -v*P w y:=by
    rw [←hh];unfold right P box Data.a Data.b Data.c v;field_simp;ring
  have hp:0<left u v A B:=hl.symm ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos hu) (neg_of_mul_pos_right h.2.2.2.1 ha.le)
  have hq:0<right u v A B:=hr.symm ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos hv) (neg_of_mul_pos_right h.2.2.2.2.2 ha.le)
  obtain ⟨T,r,hs,hk,hl',h₁,h₂,hg,hm⟩:=pursue hu hv hn hp hq
  have hi:T.i 0=A ∧ T.j 0=B:=by unfold Trail.i Trail.j;rw [h₁,h₂];exact unlock (add_pos hu hv).ne' hk.symm hl'.symm
  have h₀:T.here 0=w:=by unfold Trail.here;rw [h₁,h₂,hi.1,hi.2,hh]
  have ht:T.middle 0=t:=by unfold Trail.middle;rw [hi.2,hi.1];unfold B;field_simp
  have hv':T.Ready 0:=by
    unfold Trail.Ready Trail.front Trail.hind Trail.opening Trail.deck Ridge.hi
    rw [h₀,h₁,h₂,ht,hi.1,hi.2,hh]
    have hx':x*u= -1:=by unfold u;field_simp
    have hy':y*v=1:=by unfold v;field_simp
    exact ⟨hc,hA,by linarith only [hx',mul_lt_mul_of_pos_right h.1 hu],
      by linarith only [hy',mul_lt_mul_of_pos_right h.2.1 hv],
      pos_of_mul_neg_right h.2.2.2.2.1 ha.le,by simpa [Data.test] using Data.testing.mp ho (1,0) (by simp)⟩
  refine ⟨T,r,⟨hs.le,hv',hm⟩,h₀,?_⟩
  change -(T.i r)*T.U r*T.V r=0
  rcases hg with hg|hg <;>simp [hg]
end Ridge
end Chambers.Portico

import PorticoProgram261
import PorticoHot261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {z:ℝ→Plane} {u:ℝ→ℝ} {L:Plane→ℝ}
structure History (f:Coeff) (K:Set Plane) (z:ℝ→Plane) (u:ℝ→ℝ):Prop where
  speed:Continuous u
  pos:∀t,0<u t
  path:∀t,z t∈K
  ode:∀t,HasDerivAt z (u t • vel f (z t)) t
lemma History.cont (h:History f K z u):Continuous z:=continuous_iff_continuousAt.mpr fun t=>(h.ode t).continuousAt
lemma History.make {y:ℝ→Space} (hy:Trajectory f y) (hp:0<(y 0).2) (hk:∀t,affine (y t)∈K):
    History f K (affine ∘ y) (fun t=>(y t).2):=
    ⟨hy.cont.snd,hy.height_pos hp,hk,fun t=>hy.affine_rate (hy.height_pos hp t).ne'⟩
lemma History.knot (hp:p∈K) (hh:vel f p=0):History f K (fun _=>p) (fun _=>1):=
    ⟨continuous_const,fun _=>one_pos,fun _=>hp,by intro t;rw [hh,smul_zero];exact hasDerivAt_const ..⟩
theorem through (h:Carrier f K) (hp:p∈K):∃z u,History f K z u ∧ z 0=p:=by
  by_cases he:vel f p=0
  · exact ⟨_,_,History.knot hp he,rfl⟩
  obtain ⟨y,hy,hp,he,hk⟩:=h.arc _ hp he
  exact ⟨_,_,History.make hy hp hk,he⟩
lemma not_both (h:Carrier f K) (hc:Continuous L) (hn:noKnots f K L)
    (hm:∀z u,History f K z u→∀x y,x<y→0<L (z x)→0≤L (z y)):¬both K L:=
  h.returns L hc hn (fun y hy hp hk=>hm _ _ (History.make hy hp hk))
theorem fixed_value (h:Carrier f K) (hf:(zeros f).Finite) (hc:Continuous L)
    (hm:∀z u,History f K z u→Monotone (L ∘ z)) (hp:p∈K) (hq:q∈K):L p=L q:=by
  wlog he:L p≤L q generalizing p q
  · exact (this hq hp (le_of_not_ge he)).symm
  apply he.eq_of_not_lt
  intro hh
  have hn:¬Ioo (L p) (L q)⊆L '' zeros f:=fun hj=>(Ioo_infinite hh) ((hf.image L).subset hj)
  obtain ⟨r,hr,hr'⟩:=not_subset.mp hn
  apply not_both (L:=fun p=>L p-r) h (hc.sub continuous_const) ?_ ?_ ⟨⟨p,hp,sub_neg.mpr hr.1⟩,q,hq,sub_pos.mpr hr.2⟩
  · exact fun p _ he he' =>hr' ⟨_,he,sub_eq_zero.mp he'⟩
  exact fun z u hz _ _ hst hs=>sub_nonneg.mpr ((sub_pos.mp hs).le.trans (hm z u hz hst.le))
lemma arrow {A B:ℝ→ℝ} (ha:Continuous A) (hd:∀t,HasDerivAt u (A t*u t+B t) t)
    (he:∀t,0≤B t) (ht:∀s t,s<t→∃r∈Ioo s t,0<B r):StrictMono (fun t=>Barrier.scale A t*u t):=by
  let v:=fun t=>Barrier.scale A t*u t
  have hv t:HasDerivAt v (Barrier.scale A t*B t) t:=Barrier.weighted_rate ha (hd t)
  have hm:Monotone v:=monotone_of_deriv_nonneg (fun t=>(hv t).differentiableAt)
    (fun t=>by rw [(hv t).deriv];exact mul_nonneg (Barrier.scale_pos _ _).le (he t))
  intro s t hst
  obtain ⟨r,hr,hu⟩:=ht s t hst
  refine (hm hst.le).lt_of_ne fun hh=>?_
  have hx:v=ᶠ[𝓝 r] fun _=>v s:=by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
    exact ((hm hy.2.le).trans_eq hh.symm).antisymm (hm hy.1.le)
  exact (mul_pos (Barrier.scale_pos _ _) hu).ne' ((hv r).unique ((hasDerivAt_const r _).congr_of_eventuallyEq hx))
lemma same (h:Carrier f K) (hc:Continuous L)
    (ha:∀z u,History f K z u→∃w:ℝ→ℝ,(∀t,0<w t) ∧ StrictMono (fun t=>w t*L (z t))):
    (∀p∈K,0<L p) ∨ (∀p∈K,L p<0):=by
  have hn:noKnots f K L:=by
    intro p hp hh he
    obtain ⟨w,_,hw⟩:=ha _ _ (History.knot hp hh)
    have ht:=hw (show (0:ℝ)<1 by norm_num)
    simp [he] at ht
  have hb:=not_both h hc hn (by
    intro z u hz x y hxy hp
    obtain ⟨w,hw,hs⟩:=ha _ _ hz
    exact (pos_of_mul_pos_right ((mul_pos (hw x) hp).trans (hs hxy)) (hw y).le).le)
  have he (p:Plane) (hp:p∈K):L p≠0:=by
    intro he;obtain ⟨z,u,hz,hp⟩:=through h hp
    obtain ⟨w,hw,hm⟩:=ha _ _ hz
    have hu:=hm (show (-1:ℝ)<0 by norm_num)
    have hv:=hm (show (0:ℝ)<1 by norm_num)
    simp only [hp,he,mul_zero] at hu hv
    exact hb ⟨⟨_,hz.path _,neg_of_mul_neg_right hu (hw _).le⟩,_,hz.path _,pos_of_mul_pos_right hv (hw _).le⟩
  by_cases ht:∃p∈K,0<L p
  · exact .inl (fun p hp=>(le_of_not_gt (fun hh=>hb ⟨⟨p,hp,hh⟩,ht⟩)).lt_of_ne (he p hp).symm)
  exact .inr (fun p hp=>(le_of_not_gt (fun hh=>ht ⟨p,hp,hh⟩)).lt_of_ne (he p hp))
end Chambers.Portico

import PorticoDescent261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Ridge
open Data (P H R model score)
variable {u v A B k l:ℝ}
variable {T:Trail} {s:ℝ}
lemma bill (p:Plane):Data.cost (box u v A B) (s • price u v A B) (-s*u*v) p=s*A*(u*p.1+p.2)^2*(v*p.1-p.2)^2:=by
  simp [Data.cost,price,Data.a,Data.b,Data.c,Data.d,box];ring
lemma covered (hi:0<A) (hs:0<s) (hm:B=A*t) (hp:0<P (box u v A B) t):
    Data.Spent (box u v A B) (s • price u v A B) (-s*u*v):=by
  refine ⟨fun p=>by rw [bill];positivity,?_,?_⟩
  · refine ⟨(-1,u),(1,v),by simp,by simp,fun p h=>?_⟩
    rw [bill] at h
    unfold wedge;dsimp
    rcases mul_eq_zero.mp h with ha|hb
    · left;linarith only [sq_eq_zero_iff.mp ((mul_eq_zero.mp ha).resolve_left (mul_pos hs hi).ne')]
    right;linarith only [sq_eq_zero_iff.mp hb]
  intro p he hy
  obtain ⟨r,hr,hk,hq⟩:=Data.locate he hy.ne
  have hz:p.1=r*p.2:=by rw [hk];unfold Data.knot;ring
  have hh:A*r-B≠0:=by
    intro hn
    have eq:r=t:=mul_left_cancel₀ hi.ne' ((sub_eq_zero.mp hn).trans hm)
    rw [eq] at hq
    linarith only [hq,mul_neg_of_neg_of_pos hy hp]
  rw [cubic] at hr
  rw [bill,hz]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hh) with hh|hh
  · rw [show u*(r*p.2)+p.2=0 by linear_combination p.2*hh];ring
  rw [show v*(r*p.2)-p.2=0 by linear_combination -p.2*hh];ring
lemma express {G:ℝ→Data} {d:Data} (h:HasDerivAt G d t):HasDerivAt (fun t=>model (G t)) (Data.delta d) t:=by
  have hc:DifferentiableAt ℝ model (G t):=by
    apply differentiableAt_pi.mpr
    intro i;fin_cases i <;>simp [model,Data.a,Data.b,Data.c,Data.d] <;>fun_prop
  have he:=hc.hasFDerivAt.comp_hasDerivAt t h
  have hd:HasDerivAt (Data.slide (G t) d) d 0:=by
    unfold Data.slide
    exact (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add (G t)).congr_deriv (one_smul _ _)
  have hh:HasFDerivAt model (fderiv ℝ model (G t)) (Data.slide (G t) d 0):=by simpa [Data.slide] using hc.hasFDerivAt
  have ht:=hh.comp_hasDerivAt 0 hd
  exact he.congr_deriv (ht.unique (Data.move_slide (u:=G t) (z:=d)))
lemma Trail.Along.bill (h:T.Along x y) (ht:t∈Icc x y) (hs:T.Step t s):
    Data.Spent (T.here t) (s • T.next t) (-s*T.U t*T.V t):=by
  have hi:=h.ready t ht
  exact covered hi.2.1 hs.pos (Trail.same hi.2.1.ne') hi.2.2.2.2.1
lemma Trail.Along.shine (h:T.Along x y) (hv:Data.Glow (T.here x)):∀t∈Icc x y,Data.Glow (T.here t):=by
  have hc (t) (ht:t∈Ioc x y):Data.Open (T.here t) ∧ 0<score (T.here t):=
    ⟨h.region ⟨ht.1.le,ht.2⟩, hv.2.1.trans (h.grows ⟨le_rfl,h.1⟩ ⟨ht.1.le,ht.2⟩ ht.1)⟩
  refine Data.shine hv h.flow hc (fun t ht hn=>?_ )
  have he:t∈Icc x y:=⟨ht.1.le,ht.2⟩
  obtain ⟨s,hs⟩:=h.2.2 t he
  obtain ⟨ho,hp⟩:=hc t ht
  by_cases hh:(T.here t).a=0
  · exact (show Data.Colour (T.here t) from ⟨ho,hh.ge,(h.ready t he).1.le,hp⟩).blank
  exact Data.pilot ho hp hh (h.bill he hs) rfl (express hs.ode) hn
end Ridge
namespace Data
variable {u:Data} {s:ℝ}
lemma Three.perturb (h:Three u x t y):∃ᶠv in 𝓝 u,a v=a u ∧ ∃r,Three v r t y ∧ r+y≠0:=by
  let G:=fun s=>radial (a u) s t y
  have he:G x=u:=h.2.2.1.symm
  have hc:Continuous G:=by unfold G radial;fun_prop
  have hi:∀ᶠr in 𝓝 x,Three (G r) r t y:=by
    have hl:Continuous (fun s=>a u*P (G s) s):=by unfold P a b c;fun_prop
    have hr (p:ℝ):Continuous (fun s=>a u*P (G s) p):=by unfold P a b c;fun_prop
    have h₁:0<a u*P (G x) x:=by rw [he];exact h.2.2.2.1
    have h₂:a u*P (G x) t<0:=by rw [he];exact h.2.2.2.2.1
    have h₃:0<a u*P (G x) y:=by rw [he];exact h.2.2.2.2.2
    filter_upwards [eventually_lt_nhds h.1,hl.continuousAt.eventually_const_lt h₁,
      (hr t).continuousAt.eventually_lt_const h₂,(hr y).continuousAt.eventually_const_lt h₃] with r hk ha hb hd
    exact ⟨hk,h.2.1,rfl,ha,hb,hd⟩
  have hh:Tendsto G (𝓝[>] x) (𝓝 u):=he ▸ (hc.tendsto x).mono_left nhdsWithin_le_nhds
  apply hh.frequently;apply Eventually.frequently
  have hk:∀ᶠr in 𝓝[>] x,r+y≠0:=by
    by_cases hh:x+y=0
    · filter_upwards [eventually_mem_nhdsWithin] with r hr;exact (show 0<r+y by linarith only [show x<r from hr,hh]).ne'
    exact ((continuousAt_id.add continuousAt_const).eventually_ne hh).filter_mono nhdsWithin_le_nhds
  filter_upwards [hi.filter_mono nhdsWithin_le_nhds,hk] with r hr hh
  exact ⟨rfl,r,hr,hh⟩
theorem Visit.all (h:Visit f u) (hv:Glow u):Visit f porch:=by
  rcases le_or_gt 0 (a u) with ha|ha
  · exact h.warm hv ha
  obtain ⟨x,t,y,hp⟩:=hv.1.three ha.ne
  obtain ⟨w,⟨he,r,hr,ht⟩,hm,hg⟩:=(hp.perturb.and_eventually (h.near.and hv.near)).exists
  have hh:a w<0:=he.trans_lt ha
  have hc:0<c w:=by have hi:=hg.2.1;unfold score at hi;linarith only [hi,hh]
  obtain ⟨T,s,hs,h₀,he⟩:=Ridge.port hr hh hc ht hg.1
  have hk:=hs.shine (h₀.symm ▸ hg)
  have hf:Visit f (T.here 0):=h₀.symm ▸ hm
  exact (hf.move hs.1 hs.flow hk).warm (hk s ⟨hs.1,le_rfl⟩) he.ge
end Data
end Chambers.Portico

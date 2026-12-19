import PorticoPennTurn261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Penn
open Data (a b c d H R P score two)
variable {u z:Data} {r s K J l:ℝ}
lemma push_key (h:Data.Ember f u) (ha:0<a u) (ho:Solo f) (hb:b u≠1):
    ∃z,Data.Crest f z:=by
  obtain ⟨t,hH,hk⟩:=Data.choose_key h.1 ha.ne'
  have hP:=Data.pole h.1 hH
  have ht:t≠0:=by intro he;rw [he,H,R] at hH;apply hb;linarith only [hH]
  obtain ⟨l,r,hp⟩:=h.1.split ha.ne'
  have hc:c u<0:=by have hi:=h.2.1;unfold score at hi;linarith only [hi,ha]
  have hm:l*r<0:=by rw [hp.c_eq,mul_assoc] at hc;exact neg_of_mul_neg_right hc ha.le
  have hl:l<0:=by by_contra! hi;exact hm.not_ge (mul_nonneg hi (hi.trans hp.1.le))
  have hr:0<r:=pos_of_mul_neg_right hm hl.le
  have he:P u r=0:=by rw [hp.factor];ring
  have hn:r≠t:=fun hh=>hP (hh ▸ he)
  let K:=P u t/t
  let J:=R u r/(1+r^2)
  have hj:0<1+r^2:=by positivity
  have hJ:J<0:=div_neg_of_neg_of_pos (neg_of_mul_neg_right (hp.criterion.mp h.1).2 ha.le) hj
  have hK:K≠0:=div_ne_zero hP ht
  have hz:P u t=K*t:=(div_mul_cancel₀ _ ht).symm
  have hlock:Lock K J r t u:=by
    refine ⟨he,hz,(div_mul_cancel₀ _ hj.ne').symm,?_⟩
    rw [H,hz] at hH;linear_combination hH
  let T:=make K J r t hK hJ
  have hi (s:ℝ) (hs:s∈Ico (0:ℝ) 1):∃w,T.Step s w:=⟨_,bends hK hJ hr ht hn hs⟩
  have he:T.here 0=u:=by change box K J (drain r 0) (drain t 0)=_;rw [begin_dr,begin_dr,hlock.eq hr.ne' hn]
  have hg:Trace.Ready (T.here 0):=by rw [he];exact ⟨ha,h.1⟩
  have hh:Tendsto (fun s=>T.U s*T.V s) (𝓝[<] 1) (𝓝 0):=by
    change Tendsto (fun s=>drain r s*drain t s) _ _;simpa using (small r).mul (small t)
  obtain ⟨x,hx,hh⟩:=Trace.high hi hg hh (little hn)
  have h₀:Data.Pennant f (T.here 0,T.V 0):=by rw [he,show T.V 0=t from begin_dr t];exact ⟨h,fun _=>hk⟩
  exact Trace.soar (fun t ht=>hi t ⟨ht.1,ht.2.trans_lt hx.2⟩) hg.1 hx.1 h₀ ho hh
end Penn
namespace Data
variable {u:Data}
theorem Ember.move (h:Ember f u) (ho:Solo f):∃z,Crest f z:=by
  rcases colours h.1 h.2.1 (live h.1 h.2.1 ho h.2.2.1) with h'|h'
  swap;exact h.cold ho h'.1
  rcases eq_or_ne (b u) 1 with hb|hb
  swap;exact Penn.push_key h h'.1 ho hb
  let G:=fun x:ℝ=>((a u,1+x),u.2)
  have hc:Continuous G:=by unfold G;fun_prop
  have he:G 0=u:=by unfold G;rw [add_zero,←hb]
  have hj:Tendsto G (𝓝[>] 0) (𝓝 u):=he ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,hh,ht⟩:=((hj.eventually (h.open' ho)).and eventually_mem_nhdsWithin).exists
  exact Penn.push_key hh h'.1 ho (show 1+t≠1 from (lt_add_of_pos_right _ ht).ne')
end Data
end Chambers.Portico

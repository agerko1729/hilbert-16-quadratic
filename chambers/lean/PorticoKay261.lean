import PorticoDraft261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z:Data} {s r:ℝ}
lemma align (he:vel (model u) p=0) (ht:Taut (model u) 0) (ha:Hinge.All (model u) p):
    Hinge.Aligned (model u) p:=by
  intro v hn hd
  refine (ha v hd).lt_of_ne ?_
  intro hh
  rw [Rotor.spin hn hd] at hh
  have hk:1+Rotor.E u v*Rotor.yy v p=0:=(mul_eq_zero.mp hh.symm).resolve_left (sq_pos hn).ne'
  have hy:Rotor.yy v p≠0:=fun hi=>by rw [hi,mul_zero,add_zero] at hk;exact one_ne_zero hk
  have hv:=Rotor.vertical (p:=p) (u:=u) hn
  rw [he,show Rotor.yy v 0=0 by simp [Rotor.yy,Rotor.Y,wedge],show Rotor.D u v=0 from hd] at hv
  have hg:=ht _ hn hd
  rw [pivot] at hg
  apply mul_ne_zero (show Rotor.H u v≠0 from hg) (pow_ne_zero 2 hy)
  linear_combination -hv - Rotor.xx v p *hk
def Keyed (u:Data) (t:ℝ):= ∀p,vel (model u) p=0→p≠0→Hinge.Aligned (model u) p→p.1=t*p.2
lemma lone (hl:Open u) (ha:vel (model u) p=0) (hb:vel (model u) q=0)
    (hp:p≠0) (hq:q≠0) (hh:Hinge.Aligned (model u) p) (hk:Hinge.Aligned (model u) q):p=q:=by
  by_contra hn
  have hi:=hh.fair (home hl) rot.rot ha hp q hb (Ne.symm hn) hq
  have hj:=hk.fair (home hl) rot.rot hb hq p ha hn hp
  linarith only [hi,hj,Hinge.flip ha hb]
lemma choose_key (hl:Open u) (ha:a u≠0):∃t,H u t=0 ∧ Keyed u t:=by
  by_cases hh:∃p,vel (model u) p=0 ∧ p≠0 ∧ Hinge.Aligned (model u) p
  · obtain ⟨p,he,hn,hk⟩:=hh
    obtain ⟨t,ht,hp,_⟩:=locate he (fun hi=>hn (no_flat ha he (trace.trans hi)))
    refine ⟨t,ht,fun q hq h₀ hi=>?_⟩
    rw [lone hl hq he h₀ hn hi hk,hp];unfold knot;ring
  obtain ⟨x,t,y,h⟩:=hl.three ha
  exact ⟨x,by rw [h.poly];ring,fun _ he hn hi=>(hh ⟨_,he,hn,hi⟩).elim⟩
lemma keyed_limit (hl:Open u) (hh:∃ᶠv:Data×ℝ in 𝓝 (u,t),Keyed v.1 v.2):Keyed u t:=by
  intro p hp hn hi
  let L:=fun v:Data×ℝ=>model v.1
  have hc:Tendsto L (𝓝 (u,t)) (𝓝 (model u)):=(continuous.comp continuous_fst).tendsto _
  obtain ⟨b,hb⟩:=Zeros.branch_exists hp ((home hl).simple p hp)
  have hj:Tendsto (b ∘ L) (𝓝 (u,t)) (𝓝 p):=hb.start ▸ hb.continuous.tendsto.comp hc
  by_contra he
  have hz:Tendsto (fun v:Data×ℝ=>(b (L v)).1-v.2*(b (L v)).2) (𝓝 (u,t)) (𝓝 (p.1-t*p.2)):=
    hj.fst_nhds.sub ((continuous_snd.tendsto _).mul hj.snd_nhds)
  apply hh
  filter_upwards [hc.eventually hb.solves,hj.eventually (eventually_ne_nhds hn),
    (hc.prodMk_nhds hj).eventually hi.near,hz.eventually (eventually_ne_nhds (sub_ne_zero.mpr he))] with v hv hn hi he h
  exact he (sub_eq_zero.mpr (h _ hv hn hi))
lemma pole (hl:Open u) (hh:H u t=0):P u t≠0:=by
  intro hn
  have hv:R u t=0:=by unfold H at hh;rw [hn,mul_zero,zero_add] at hh;exact hh
  apply leading_of_good_infinity (home hl).inf (t,1) (by simp)
  ext <;>simp [hom,model] <;>unfold P R at * <;>linarith only [hn,hv]
lemma Keyed.near (h:Keyed u t) (hl:Open u) (ht:Taut (model u) 0) (hH:H u t=0):
    ∀ᶠv:Data×ℝ in 𝓝 (u,t),H v.1 v.2=0→Keyed v.1 v.2:=by
  let L:=fun v:Data×ℝ=>model v.1
  have hc:Tendsto L (𝓝 (u,t)) (𝓝 (model u)):=(continuous.comp continuous_fst).tendsto _
  by_cases hh:∃p,vel (model u) p=0 ∧ p≠0 ∧ Hinge.Aligned (model u) p
  · obtain ⟨p,he,hn,hk⟩:=hh
    have hx:=h p he hn hk
    have hy:p.2≠0:=fun hi=>hn (Prod.ext (by rw [hx,hi,mul_zero];rfl) hi)
    obtain ⟨r,_,hp,_⟩:=locate he hy
    have hr:r=t:=mul_right_cancel₀ hy ((show r*p.2=p.1 by rw [hp];unfold knot;ring).trans hx)
    subst r
    let J:=fun v:Data×ℝ=>knot v.1 v.2
    have hj:ContinuousAt J (u,t):=by
      have hn:=pole hl hH
      have hd:Continuous (fun v:Data×ℝ=>P v.1 v.2):=by unfold P a b c;fun_prop
      exact (continuousAt_snd.div hd.continuousAt hn).prodMk (continuousAt_const.div hd.continuousAt hn)
    have ho:Tendsto J (𝓝 (u,t)) (𝓝 p):=hp.symm ▸ hj.tendsto
    filter_upwards [(hc.prodMk_nhds ho).eventually hk.near,(continuous_fst.tendsto (u,t)).eventually hl.near] with v hk hl he q hh hn hi
    have hd:=pole hl he
    rw [lone hl hh (stationary he hd) hn (knot_ne hd) hi hk];unfold knot;ring
  have hm:=home hl
  obtain ⟨b,hb,hv⟩:=Zeros.exists_bijections (leading_of_good_infinity hm.inf) hm.simple
  have ha:∀ᶠv:Data×ℝ in 𝓝 (u,t),∀p∈zeros (model u),b p (L v)≠0→¬Hinge.Aligned (L v) (b p (L v)):=by
    apply (Zeros.finite (leading_of_good_infinity hm.inf) hm.simple).eventually_all.mpr
    intro p hp
    rcases eq_or_ne p 0 with rfl|hn
    · filter_upwards [(hc.prodMk_nhds tendsto_const_nhds).eventually (hb _ hp).unique] with v hi hn
      exact (hn (hi zero)).elim
    have hj:Tendsto (b p ∘ L) (𝓝 (u,t)) (𝓝 p):=by
      have he:=(hb _ hp).continuous.tendsto.comp hc
      rw [(hb _ hp).start] at he;exact he
    by_contra! he
    exact hh ⟨p,hp,hn,align hp ht (Hinge.All.limit hl ((hc.prodMk_nhds hj).frequently (he.mono fun _ h=>h.2.all)))⟩
  filter_upwards [ha,hc.eventually hv] with v hk hv _ p hp hn hi
  obtain ⟨q,hq,rfl⟩:=hv.2.2 hp
  exact (hk q hq hn hi).elim
end Data
end Chambers.Portico

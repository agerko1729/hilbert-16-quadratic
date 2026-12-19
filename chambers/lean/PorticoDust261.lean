import PorticoHalo261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Compass (Keyed Threat)
lemma Ruddy.near (h:Ruddy f):∀ᶠg in 𝓝 f,vel g 0=0→Ruddy g:=by
  have hc:Continuous (fun g:Coeff=>tr g 0):=by unfold tr;fun_prop
  exact (hc.continuousAt.eventually_lt_const h.2).mono (fun _ ht he=>⟨he,ht⟩)
lemma Ruddy.shade (h:Ruddy f) (hr:Corners.Room f 0) (hc:¬circuit f):∃ᶠg in 𝓝 f,Ruddy g ∧ g∈U ∧ Hinge.Same f g:=by
  refine ((Unfold.centered (hr.nobad h.2.ne) hr.inf hc h.1 h.2.ne).and_eventually h.near).mono ?_
  rintro g ⟨⟨hg,he,hh⟩,ht⟩
  exact ⟨ht he,hg,fun v=>(hh v).symm⟩
lemma Ruddy.dust (h:Ruddy f) (k:Hinge.Pier.Yard f 0) (hc:∃G,(field f).PeriodicOrbit G):
    ∃ᶠg in 𝓝 f,Ruddy g ∧ Keyed g:=by
  obtain ⟨p,⟨M,m,hm,hd⟩,hp⟩:=Hinge.least k.1.low
  have hi:act M 0+m=m:=by rw [act_zero,zero_add]
  have hz:vel p.make m=0:=hi ▸ Hinge.zero_push hm h.1
  have ht:tr p.make m<0:=hi ▸ (hm.eigenvalues 0).1.trans_lt h.2
  have hy:Hinge.Direct p.make m:=hi ▸ direct_push (yard_dir k) hm hd
  obtain ⟨G,hG⟩:=hc
  have ha:Hinge.Proper p:=by
    apply hp.proper ht.ne
    have hg:=hm.conjugacy.periodic hG
    have hr:Corners.Room p.make m:=⟨Hinge.Map.low ⟨_,_,hm,hd⟩ k.1.low,hz,hi ▸ k.1.det.trans_eq (hm.eigenvalues 0).2.symm⟩
    exact ⟨_,(Hinge.cycle hr ht.ne hg).1, (field_eval ..).trans hz,hr.surround hg⟩
  let N:=inv M
  have hv:0<determinant N:=det_inv_pos hd
  let A:=fun z:Coeff×Plane=>change N (-act N z.2) z.1
  have hA:Continuous A:=change_cont continuous_const (by unfold act;fun_prop) continuous_fst (fun _=>hv.ne')
  have he:A (p.make,m)=f:=(change_spec _ _ _ hv.ne').unique hm.inverse
  have hr:Tendsto (fun t=>A ((Corners.push p m t).make,Corners.shift m t)) (𝓝[>] 0) (𝓝 f):=by
    rw [←he];exact (hA.tendsto _).comp (Hinge.tend hz)
  apply hr.frequently
  apply Eventually.frequently
  filter_upwards [ha.move (Hinge.Aligned.height (fun v hn _=>hy _ hn)),hr.eventually h.near] with t hh hk
  have he:=change_spec N (-act N (Corners.shift m t)) (Corners.push p m t).make hv.ne'
  have hp:=Hinge.zero_push he (Corners.pushed p m t)
  rw [add_neg_cancel] at hp
  exact ⟨hk hp,Compass.from_sharp he hv ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩⟩
lemma ClearSky.dust (h:ClearSky f) (ht:Ruddy f):∃ᶠg in 𝓝 f,Ruddy g ∧ Keyed g:=by
  obtain ⟨G,hG,_⟩:=h.2.2.self_of_nhds ht.1
  exact ht.dust h.1 ⟨G,hG⟩
lemma lower_convex:Convex ℝ {g|Ruddy g}:=by
  rintro a ha b hb x y hx hy hh
  have hz:vel (x • a+y • b) 0=x • vel a 0+y • vel b 0:=by ext <;>simp [vel,hom]
  have ht:tr (x • a+y • b) 0=x*tr a 0+y*tr b 0:=by simp [tr];ring
  refine ⟨by rw [hz,ha.1,hb.1,smul_zero,smul_zero,add_zero],?_⟩
  rw [ht];rcases hx.eq_or_lt with hx|hx
  · subst x;rw [zero_mul,zero_add,show y=1 by linarith only [hh],one_mul];exact hb.2
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hx ha.2) (mul_nonpos_of_nonneg_of_nonpos hy hb.2.le)
end Chambers.Portico

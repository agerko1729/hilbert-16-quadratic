import SkiesJetModel261
import SkiesMiddleBand261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel Trine
variable {f g:Coeff} {M:Matrix2} {w:Data} {c:ℝ}

def Emerge (f:Coeff):=∀ᶠ g in 𝓝 f,vel g 0=0→tr g 0<0→∃K,Binest.Circle g 0 K
theorem emerge {P:Sct.Base} (h:Sct.Cut.shelter P) (hi:¬badInfinity P.W) (hs:SimpleZeros P.W):Emerge P.W:=by
  have hj:Continuous Sct.reverse:=reflect_cont.comp continuous_neg
  filter_upwards [(hj.tendsto _).eventually (h hi hs).2] with g hg hz ht
  have hr:0<tr (Sct.reverse g) 0:=by
    have:=Sct.Hold.reverse_mark g 0
    rw [flipY_zero] at this;rw [this];exact neg_pos.mpr ht
  obtain ⟨K,hK,hp⟩:=hg ⟨(Sct.Hold.reverse_base _).mpr hz,hr⟩
  have he:=Sct.Hold.flip_orbit hK hp
  rw [show Sct.reverse (Sct.reverse g)=g from orient_twice (true,true) g,flipY_zero] at he
  exact ⟨_,he.1,he.2,hz⟩
theorem Bridge.emerge (h:Bridge M c f g) (he:Emerge f):Emerge g:=by
  let F:=fun k:Coeff=>c⁻¹ • change (inv M) 0 k
  have hd:=inv_nondegenerate M h.direct.ne'
  have hh:Continuous F:=(show Continuous (change (inv M) 0) from change_cont continuous_const continuous_const continuous_id (fun _=>hd)).const_smul c⁻¹
  have hf:F g=f:=by
    have hv:Pushes (inv M) 0 g (c • f):=by simpa [act_zero] using h.push.inverse
    unfold F;rw [(change_spec _ _ _ hd).unique hv,smul_smul,inv_mul_cancel₀ h.scale.ne',one_smul]
  filter_upwards [(hf ▸ hh.tendsto g).eventually he] with k hk hz ht
  have hp:Pushes (inv M) 0 k (c • F k):=by
    unfold F;rw [smul_smul,mul_inv_cancel₀ h.scale.ne',one_smul];exact change_spec _ _ _ hd
  have ha:Pushes M 0 (c • F k) k:=by
    apply Binest.push_vel h.direct.ne'
    intro x
    have hw:=hp.forward (act M x)
    rw [inv_act M x h.direct.ne',add_zero] at hw
    rw [add_zero,hw,act_inv _ _ h.direct.ne']
  have hr:=hp.forward 0
  rw [act_zero,add_zero,hz,act_zero,scaled_speed] at hr
  have hv:=(hp.eigenvalues 0).1
  rw [act_zero,add_zero,smul_tr] at hv
  obtain ⟨K,hK⟩:=hk ((smul_eq_zero.mp hr).resolve_left h.scale.ne')
    (neg_of_mul_neg_right (hv.trans_lt ht) h.scale.le)
  exact (show Bridge M c _ k from ⟨h.direct,h.scale,ha⟩).period hK

def Signal (w:Data):=∃t<0,Wake (atRate w t)
theorem rzero (h:w.Roots) (ht:Weak w):atRate w 0=w:=by
  have hv:rate w=0:=by rw [rate,←h.tq,ht,mul_zero]
  rw [←hv,rt_self]
theorem from_core (h:w.Roots) {K:Set Plane} (hk:Binest.Circle (core w) 0 K):Wake w:=by
  have he:=hk.push (move h).inverse
  simp only [act_zero,zero_add,act_neg,neg_neg] at he
  rw [show act (inv Id2) w.q=w.q by nth_rw 1 [←act_id w.q];exact inv_act _ _ (move h).nonsingular] at he
  exact ⟨_,he⟩
theorem Emerge.signal (h:Emerge (core w)) (hr:w.Roots) (ht:Weak w):Signal w:=by
  have hi:∀ᶠ t in 𝓝[<] (0:ℝ),t<0:=self_mem_nhdsWithin
  have hh:= (continuous_core hr).tendsto 0
  rw [rzero hr ht] at hh
  obtain ⟨t,hp,hq⟩:=(hi.and ((hh.eventually h).filter_mono nhdsWithin_le_nhds)).exists
  have he:=at_roots hr t
  obtain ⟨K,hk⟩:=hq (normal he).zero ((track he).1.trans_lt (at_neg hr hp))
  exact ⟨t,hp,from_core he hk⟩
theorem Table.signal {P:Table} (h:P.Aligned) (hc:0<c) (hs:Sct.Cut.shelter P.sec):Signal (P.model c):=by
  have he:=P.cast h hc
  have hr:=P.pos hc
  have hi:=he.interior (mt (move hr).inverse.infinity hr.chart.infty.1)
  have ht:=he.simple (simple_push (move hr) hr.regular_roots)
  exact (he.emerge (emerge hs hi ht)).signal hr (P.weak hc)
theorem Signal.not_dry (h:Signal w):¬Dry w:=by
  rintro ⟨hw,hf,hv⟩
  obtain ⟨t,ht,hh⟩:=h
  have hc:=hv.clean hw
  obtain ⟨u,hu,he⟩:=first_mul hw.h hw.ht
  have hk:Hopf.first w.f w.q<0:=he.symm ▸ mul_neg_of_pos_of_neg hu hf
  have ha:=hc.near (Hopf.cubic hc.zero hc.trace hc.positive hk.ne)
  have hb:Tendsto (fun t=>((atRate w t).f,w.q)) (𝓝 0) (𝓝 (w.f,w.q)):=by
    simpa only [rzero hw.h hw.ht] using ((continuous_rate hw.h).prodMk (continuous_const (y:=w.q))).tendsto 0
  have hj:∀ᶠ s in 𝓝[<] (0:ℝ),s∈Ioo t 0:=Ioo_mem_nhdsLT ht
  obtain ⟨s,hs,hq⟩:=(hj.and ((hb.eventually ha).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨G,hG⟩:=hh.recedes (at_roots hw.h t) (show s∈Ico (rate (atRate w t)) 0 by rw [rt];exact ⟨hs.1.le,hs.2⟩)
  rw [reset] at hG
  have hk:=(hq (at_roots hw.h s).zn.2.1).1 (mul_pos_of_neg_of_neg (at_neg hw.h hs.2) hk)
  have he:=Return.orbit_isolated (nonneutral hk.1) hG.orbit
  rw [hk.2] at he;exact he
end Chambers.Skies.Median.Jet
import HoldTweak261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine Wheel Twin
open Node.Elliptic (Usable Related)
variable {f:Coeff} {P:Base} {r:ℝ}
structure Key (P:Base) where
  a:Pair
  M:Matrix2
  v:Plane
  direct:0<determinant M
  link:Pushes M v (a.form (-a.β)) (model P)
  center:act M (1,0)+v=0
  good:a.Good
  side:a.β<0
  sign:a.quantity<0
theorem key_of (h:Rich.Tract P r) (hs:0<P.first):Nonempty (Key P):=by
  obtain ⟨p,hp,hj,hn⟩:=tract_companion h
  let q:=flipY p
  have hq:vel (model P) q=0:=(reverse_zero _ _).mpr hp
  have hd:0<det (model P) q:=by unfold model q;rw [reverse_area];exact hj
  have hv:0≠q:=by
    intro e
    exact hn (by rw [←flipY_twice p,show flipY p=0 from e.symm,flipY_zero])
  have hA:Apex (model P):=tract_apex h
  have ht:0<tr (model P) q:=(hA.other _ hq hd hv.symm).1
  have he:P.op.W=model P:=P.op_eq
  have hm:Tests.At (model P) 0:=he ▸ Rich.seen P.op
  have hb:0<Network.sense (model P) 0:=by simp [model_S,SecWeak.S,Network.sense,jac]
  obtain ⟨a,e,ha,hf⟩:=Adapt.normalize hm hb ⟨hq,hd⟩ hv
  have hk:=Adapt.positive hm hb hq hv
  have hh:=Adapt.p_point (model P) 0 q
  have hl:=Adapt.q_point (model P) 0 q
  change act _ (1,0)+_=0 at hh
  change act _ (-1,0)+_=q at hl
  have heq:e= -a.β:=by
    have hz:=(hf.eigenvalues (1,0)).1
    rw [hh,Pair.rate,hA.trace] at hz;linarith
  subst e
  rw [←hl,(hf.eigenvalues _).1,Pair.rate] at ht
  have hi:a.quantity<0:=(Rich.sign_push (P:=P.op) ha zero_lt_one
    (by rw [one_smul,he];exact hf) hh).mpr (by rw [P.op_first];exact neg_neg_of_pos hs)
  exact ⟨⟨a,_,_,hk,hf,hh,ha,by linarith,hi⟩⟩
theorem Key.opens (k:Key P) (hA:Apex (model P)) (hp:Held (model P)) (hr:Related f (model P)):
    ∃(a:Pair)(t:ℝ),a.Good ∧ a.β<0 ∧ a.quantity<0 ∧ |a.β|<t ∧
      Usable (a.form t) ∧ JoinedIn U f (a.form t) ∧ occupied (a.form t) (1,0) ∧
      leadingTag (a.form t)=0 ∧ angularTag (a.form t)=1:=by
  let a:=k.a
  have hI:=Frames.transport k.link.inverse hA.inf
  obtain ⟨hl,ha⟩:=Node.Elliptic.direct_tags k.link hI k.direct
  have hd:=Node.Elliptic.tilt_dense hI (hl.trans hA.nodal) (ha.trans hA.angle)
  have hC:Continuous (change k.M k.v):=change_cont continuous_const continuous_const continuous_id
    (fun _=>k.direct.ne')
  let G:=fun t=>change k.M k.v (a.form t)
  have hG:Continuous G:=hC.comp a.cont
  have he:G (-a.β)=model P:=(change_spec _ _ _ k.direct.ne').unique k.link
  have ht:Tendsto G (𝓝[>] (-a.β)) (𝓝 (model P)):=he ▸ (hG.tendsto _).mono_left nhdsWithin_le_nhds
  have hh:∀ᶠ g in 𝓝 (model P),g∈Hopf.plus → Usable g → JoinedIn U f g ∧ occupied g 0 ∧
      leadingTag g=0 ∧ angularTag g=1:=by
    filter_upwards [hr,hA.traced hp.pressed,hp.pressed.2] with g hj ht hh hg hu
    have hv:=(ht hg).assess hu
    obtain ⟨G,hG,he⟩:=hh hg
    exact ⟨hj hg hv,⟨G,Return.orbit_isolated (nonneutral hv) hG,(field_eval ..).trans hg.1,he⟩,
      (ht hg).nodal,(ht hg).unique⟩
  obtain ⟨t,ht,hv⟩:=(eventually_mem_nhdsWithin.and (ht.eventually hh.eventually_nhds)).exists
  have hab:|(tweak a 0).β|<t:=by rw [untweak k.good,abs_of_neg k.side];exact ht
  have hc:Continuous (fun v=>|(tweak a v).β|):=by unfold tweak;fun_prop
  have hT: Tendsto (fun v=>change k.M k.v (tuned a t v)) (𝓝 0) (𝓝 (G t)):=
    (hC.tendsto _).comp (ctuned k.good t)
  obtain ⟨u,hu,⟨hg,hb,hc⟩,he,hs⟩:=(hd.and_eventually ((tweak_good k.good k.side k.sign).and
    ((hc.continuousAt.eventually_lt_const hab).and (hT.eventually hv)))).exists
  let b:=tweak a u
  have hu:Usable (b.form t):=tweak_ok k.good hg t _ hu
  have hlink:=change_spec k.M k.v (b.form t) k.direct.ne'
  have hP:change k.M k.v (b.form t)∈Hopf.plus:=by
    constructor
    · rw [←k.center,hlink.forward,b.root (by norm_num),act_zero,k.center]
    rw [←k.center,(hlink.eigenvalues _).1];exact b.source he (by norm_num)
  obtain ⟨hj,ho,hl,ha⟩:=hs hP (hu.pull hlink.inverse (det_inv_pos k.direct))
  have hj':=hlink.joined k.direct (hlink.regular.mp hj.target_mem)
  have hv:=tags_eq (mk_eq_of_joined hj'.joined_subtype)
  refine ⟨b,t,hg,hb,hc,he,hu,hj.trans hj'.symm,?_,hv.2.trans hl,hv.1.trans ha⟩
  rw [occupied_iff,hlink.sizes_eq,k.center,←occupied_iff]
  exact ho
end Chambers.Sct.Hold
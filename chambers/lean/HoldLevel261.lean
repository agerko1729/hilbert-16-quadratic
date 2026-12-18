import HoldEarly261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (Tract u w L m cap D margin cmargin root_value all_poles)
variable {f:Coeff} {P:Base} {r:ℝ}
def nearTract (P:Base) (r:ℝ):=∀ᶠ v:Base×ℝ in 𝓝 (P,r),
    v.1.cubic v.2=0 → 0<Rich.surplus v.1 v.2 → Tract v.1 v.2
theorem Stop.near_tract (h:Stop f P r):nearTract P r:=by
  have step (f:Base×ℝ→ℝ) (hc:Continuous f) (hv:0<f (P,r)) :
      ∀ᶠ v in 𝓝 (P,r),0<f v := continuousAt_const.eventually_lt hc.continuousAt hv
  have hpos:=step (fun v=>v.1.a) (by unfold Base.a;fun_prop) h.height
  have htime:=step (fun v=>v.1.d) (by unfold Base.d;fun_prop) h.time
  have hwidth:=step (fun v=>w v.1 v.2) (by unfold w Base.b Base.d;fun_prop) h.span
  have haxis:=step (fun v=>L v.1 v.2) (by unfold L Base.a Base.d;fun_prop) h.axis_pos
  have hactive:=step (fun v=>cap v.1 v.2) (by unfold cap L Base.a Base.d;fun_prop) h.gate
  have hamplitude:=step (fun v=>Rich.pressure v.1 v.2) (by unfold Rich.pressure L w Base.a Base.b Base.d;fun_prop) h.push
  have hdisc:=step (fun v=>D v.1) (by unfold D Base.a Base.b Base.h;fun_prop) h.two
  have safe (z:ℝ) (hz:z^2=1) : ∀ᶠ v:Base×ℝ in 𝓝 (P,r), 0<margin v.1 v.2 z :=
    continuousAt_const.eventually_lt (cmargin h.height
      (h.lives (root_value h.height h.two.le hz))) (h.enough h.gate hz)
  filter_upwards [hpos,htime,hwidth,haxis,hactive,hamplitude,hdisc,safe 1 (by norm_num),
    safe (-1) (by norm_num)] with v ha ht hw hl he hp hd hv hz hr hu
  exact ⟨ha,ht,hr,hu,hw,hl,he,hp,all_poles ha hd.le hv hz,hd⟩

def lock (f:Coeff) := ∃P,Rich.strip P ∧ 0<P.first ∧ Wheel.Held (model P) ∧ Node.Elliptic.Related f (model P)
def rise (P:Base) (s:ℝ) : Base:=(((P.a+s,P.b+s),(P.h,P.d)),P.z)
theorem rise_zero (P:Base):rise P 0=P:=by simp [rise,Base.a,Base.b,Base.h,Base.d,Base.z]
theorem rise_cubic (P:Base) (s r:ℝ):(rise P s).cubic r=P.cubic r:=by
  unfold Base.cubic rise Base.a Base.b Base.h Base.d;ring
theorem rise_surplus (P:Base) (s r:ℝ):Rich.surplus (rise P s) r=Rich.surplus P r:=by
  unfold Rich.surplus u w m rise Base.a Base.b Base.d;ring
theorem rise_first (P:Base) (s:ℝ):(rise P s).first=P.first+s*(P.d+3*sprout P):=by
  unfold Base.first SecWeak.ell sprout rise Base.a Base.b Base.h Base.d;ring
theorem test_held (h:Rich.strip P) (hh:Wheel.Held (model P)):field_test (model P):=by
  obtain ⟨r,hr⟩:=h
  have ha:=tract_apex hr
  exact ⟨ha.rotor.base,ha.trace,ha.inf,ha.traced hh.pressed⟩
theorem level (edge:Edge f (P,r)) (near:nearTract P r) (hd:0<P.d)
    (hr:P.cubic r=0) (hf:P.first=0) (hc:0<cap P r) (hs:0≤Rich.surplus P r)
    (hu:0<u P r) (hv:0<meter P):lock f:=by
  obtain ⟨hq,ht⟩:=tilts hd hr hf hc hs hu
  have hh:=sign_second hd hf hq ht hv
  have hz:Hopf.first (model P) 0=0:=by rw [model_mark,hf,neg_zero]
  have he:Wheel.Rotor (model P):=by rw [model_S];exact SecWeak.rotor ..
  have hj:tr (model P) 0=0:=by rw [model_S];exact (SecWeak.origin ..).2.1
  have hb:0<det (model P) 0:=by unfold model;rw [←P.op_eq];exact (Rich.seen P.op).det
  have hstep:=Hopf.quintic he.base hj hb hz (show 0<Hopf.second (model P) 0*(-1) by linarith only [hh])
  let a:=P.d+3*sprout P
  have ha:a≠0:=by
    have he:a=sprout P*(3+P.d/sprout P):=by unfold a;field_simp;ring
    rw [he];exact mul_ne_zero hq ht.ne'
  let F:=fun v:(Base×ℝ)×ℝ=>(rise v.1.1 (a*v.2),v.1.2)
  have hF:Continuous F:=by unfold F rise Base.a Base.b Base.h Base.d Base.z;fun_prop
  have h₀:F ((P,r),0)=(P,r):=by simp [F,rise_zero]
  have hT:Tendsto F (𝓝 ((P,r),0)) (𝓝 (P,r)):=by simpa only [h₀] using hF.tendsto ((P,r),0)
  obtain ⟨A,hA,B,hB,hAB⟩:=mem_nhds_prod_iff.mp (hT.eventually
    (near.and (((cmodel.comp continuous_fst).tendsto (P,r)).eventually (he.early hstep))))
  obtain ⟨s,t,⟨hsl,htu⟩,hsub⟩:=mem_nhds_iff_exists_Ioo_subset.mp hB
  obtain ⟨v,hp,hv⟩:=exists_between htu
  have hx:0<(rise P (a*v)).first:=by
    rw [rise_first,hf,zero_add]
    change 0<(a*v)*a
    rw [show a*v*a=a^2*v by ring];exact mul_pos (sq_pos_of_ne_zero ha) hp
  have ck:Continuous (fun p:Base×ℝ=>(rise p.1 (a*v)).first):=by
    unfold Base.first SecWeak.ell rise Base.a Base.b Base.h Base.d;fun_prop
  obtain ⟨⟨Q,z⟩,⟨hQ,hz⟩,hm,hp'⟩:=
    ((mem_closure_iff_frequently.mp edge).and_eventually ((show ∀ᶠ w in 𝓝 (P,r),w∈A from hA).and
      (ck.continuousAt.eventually_const_lt hx))).exists
  let G:=fun s=>rise Q (a*s)
  have cG:Continuous G:=by unfold G rise;fun_prop
  have full (s':ℝ) (hk:s'∈Icc 0 v):Rich.strip (G s') ∧ Wheel.Held (model (G s')):=by
    have hy:=hAB (show ((Q,z),s')∈A×ˢB from ⟨hm,hsub ⟨hsl.trans_le hk.1,hk.2.trans_lt hv⟩⟩)
    have ht:Tract (G s') z:=hy.1 (by change (rise Q _).cubic z=0;rw [rise_cubic];exact hz.root)
      (by change 0<Rich.surplus (rise Q _) z;rw [rise_surplus];exact hz.surplus)
    exact ⟨⟨z,ht⟩,hy.2 (tract_apex ht).rotor.base⟩
  have hs':∀k∈(model ∘ G) '' Icc 0 v,field_test k:=by
    rintro _ ⟨t,ht,rfl⟩;exact test_held (full _ ht).1 (full _ ht).2
  have hv':v∈Icc 0 v:=⟨hp.le,le_rfl⟩
  refine ⟨G v,(full _ hv').1,hp',(full _ hv').2,?_⟩
  exact hQ.2.2.wall (isPreconnected_Icc.image _ (cmodel.comp cG).continuousOn) hs'
    ⟨0,⟨le_rfl,hp.le⟩,by simp [G,model,rise_zero]⟩ ⟨v,hv',rfl⟩
theorem Stop.level (h:Stop f P r) (hf:P.first=0):lock f:=by
  have hu:0<u P r:=lt_of_le_of_ne h.toShut.seat (by
    intro he
    have hh:=clock h.root
    rw [←he,hf,mul_zero,sub_zero] at hh
    exact (mul_pos h.time h.gate).ne hh)
  exact Hold.level h.edge h.near_tract h.time h.root hf h.gate h.surplus hu h.tick
end Chambers.Sct.Hold
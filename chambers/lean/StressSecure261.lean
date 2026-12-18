import StressLink261
/-! The comparison remains in the one-cycle chamber
all along the weak repelling branch. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open Chambers.Affine Wheel
variable {P : SecPair.Base} {c : ℝ} {f : Coeff} {K G : Set Plane}

theorem not_flat {p : Offset.Raw} {M : Matrix2} {m : Plane}
    (h : Map P p 1 M m) (hr : P.r<0) (ha : 0≤landing P) (hf : 0≤P.first) : p.B≠0 := by
  intro hz
  have he : P.x*denom P=2*W₀ P*P.r := by
    apply mul_left_cancel₀ h.lobe.dp.ne'
    have h₁:=congrArg Prod.fst (h.send.boundary (P.r+(1-landing P),1-P.r))
    have h₂:=congrArg Prod.fst (h.send.boundary (P.r,1))
    have h₃:=congrArg Prod.fst (h.send.boundary (1-landing P,-P.r))
    rw [one_smul,Inject.bare] at h₁ h₂ h₃
    simp [act,hom,Offset.Raw.make,Inject.boost,h.yr,h.xl,h.xr,hz] at h₁ h₂ h₃
    rw [Inject.vval P] at h₁ h₂ h₃
    unfold denom W₀ landing SecPair.Base.d at *
    linear_combination -h₁+h₂+h₃
  have ho : P.first*denom P=P.r*(((1+P.u)*P.a+P.x^2)*denom P+
      2*W₀ P*((1+P.u)*P.r^2+P.a+P.u*landing P)) := by
    rw [first_formula];unfold coef W₀ denom at *
    linear_combination ((1+2*P.u)*P.r^2+P.u+P.a)*he
  have hu:=h.lobe.up
  have hw:=h.lobe.wp
  have hA:=h.lobe.peg
  have hd:=h.lobe.dp
  exact (mul_neg_of_neg_of_pos hr (by positivity)).not_ge (ho ▸ mul_nonneg hf hd.le)

theorem caught (h : Guard f K) (hs : Separate f K) (hd : 0<c)
    (hg : (field (bias f c)).PeriodicOrbit G) (hm : FourCycles.Surrounds G 0) (he : 0<det (bias f c) 0) :
    G⊆inner K := by
  obtain ⟨p,hp,hz⟩:=h.knot hs
  have hn:=h.nonzero hp.1
  have hv : spin (bias f c) p=0 := by rw [bias_spin];simp [spin,hz,wedge]
  have hu:=periodic_guard (h.toRotor.biased c) he hg hm
  obtain ⟨r,hr,hq⟩:=hu.point hn
  have hl : r<1 := by
    by_contra! ht
    have hh : p∈closure (inner G) := by
      rcases ht.eq_or_lt with he|ht
      · rw [←he,one_smul] at hq;exact Guard.rim_closure hq
      have ha:=rim_inner hq ⟨(inv_pos.mpr hr).le,inv_lt_one_of_one_lt₀ ht⟩
      rw [inv_smul_smul₀ hr.ne'] at ha
      exact subset_closure ha
    exact ((RegularRim.of_orbit hg).strict hu hh hn).ne' hv
  obtain ⟨z,T,hz,hG⟩:=Lift.of_periodic hg
  obtain ⟨b,hb⟩:=(lift_eq hG).symm.subset hq.1
  intro p hp'
  obtain ⟨a,rfl⟩:=(lift_eq hG).symm.subset hp'
  obtain ⟨s,hs,hs'⟩:=hz.periodic.exists_mem_Ico hz.pos b a
  have hc : affine (z s)∈inner K := by rw [←hs',show affine (z b)=r • _ from hb];exact rim_inner hp ⟨hr.le,hl⟩
  exact h.run_bwd hz.toTrajectory hd (hz.interior s) hc hs.1

theorem secured (w : Lobe P) (hd : P.d<0) (hh : Hatched P.W) : Safe P.W 0 := by
  have he : tr P.W (1,0)<0 := by simpa [SecPair.Base.W,SecWeak.S,tr] using hd
  have hz := Bench.sound w.simple w.inf w.lead w.dir (SecWeak.rotor ..) w.mark.det w.full w.post.1 w.post.2 he
  have ht : tr P.W 0=0:=(SecWeak.origin ..).2.1
  intro K hK hsep
  have hu:=hK.guard (SecWeak.rotor ..) w.mark.det
  apply hz.remove hu w.simple w.mark.det ht.ge w.inf w.lead w.dir
  apply Eventually.frequently
  have hm:=Wheel.nearby (leading_of_good_infinity w.inf) w.simple w.mark.det
  filter_upwards [(bias_limit P.W 2).eventually (hh.and hm),self_mem_nhdsWithin] with d hd he
  have hp : 0<2*d:=mul_pos (by norm_num) he
  obtain ⟨G,hG,ha⟩:=hd.1 ⟨(hu.toRotor.biased _).base,by rw [bias_tr,ht];linarith only [hp]⟩
  exact ⟨G,hG,caught hu hsep hp hG ha hd.2.2⟩

theorem available (w : Lobe P) (hd : P.d<0) (hr : P.r<0) (ha : 0<landing P)
    (h : Bench.Lit P) (hh : Hatched P.W) : Hopf.available P.W := by
  rcases lt_or_ge P.first 0 with hf|hf
  · exact (show Bench.Thread P from ⟨w,hr.le,hd,ha,hf,h⟩).available
  have hclear := w.chart_clear ha (Bench.dark w h) (fun he=>((w.offset_nonneg ha hr.le).not_gt he).elim)
  have hn:=hclear.free w.inf w.dir w.simple w.full w.mark.zero w.mark.det (secured w hd hh)
  have ho:=hclear.only
  have hi:=w.inf
  have hs:=w.simple
  have hrot : Rotor P.W := SecWeak.rotor ..
  let k:=w.at_zero
  have hc := (ho.push k.push).relative k.model (rotor_high k.push k.direct hrot) (Wheel.simple_push k.push hs)
    (mt k.push.inverse.orbital.carry_circuit hn) (not_flat w.chart hr ha.le hf) k.push k.direct
  have ht : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
  have hv := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff=>(g,(0:Plane)))).tendsto P.W
  filter_upwards [hh.near,hc,hrot.near,w.full.near hi hs,hv.eventually
    (ho.near_finite hi hs hrot.base), good_infinity_persists hi,Limit.simple_no_circuit hs hi hn,
    hv.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt w.mark.det)]
    with k hh hu hr hs hf hi hc hd hk
  apply hu.regular (hr hk.1) hs (hf hk.1 hk.2.ne') hi hc hd _ hk.2.ne'
  filter_upwards [hh,ht.continuousAt.eventually_const_lt hk.2] with y hy ht hz
  exact hy ⟨hz,ht⟩
end Chambers.Fence.Crowd.Stress

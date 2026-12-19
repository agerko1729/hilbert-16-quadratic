import PorticoSlopeCost261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z w:Data} {s r:ℝ}
lemma continuous:Continuous model:=by unfold model a b c d;fun_prop
lemma ratio:Continuous score:=by unfold score a c;fun_prop
lemma Open.near (h:Open u):∀ᶠv in 𝓝 u,Open v:=
  ((continuous.tendsto u).eventually (Zeros.leading_persists (leading_of_good_infinity (home h).inf))).mono fun _ h'=>h'.2.trans h
lemma Colour.family (h:Colour u) (ha:a u=0→a z=0) (hc:c u=0→c z=0):
    ∀ᶠt in 𝓝 (0:ℝ),Colour (u-t • z):=by
  have hi:Tendsto (fun t:ℝ=>u-t • z) (𝓝 0) (𝓝 u):=by
    have hh:Continuous (fun t:ℝ=>u-t • z):=by fun_prop
    simpa only [zero_smul,sub_zero] using hh.tendsto 0
  have he:∀ᶠt in 𝓝 (0:ℝ),0≤a (u-t • z):=by
    rcases h.2.1.eq_or_lt with hh|hh
    · exact Eventually.of_forall fun t=>by change 0≤a u-t*a z;rw [ha hh.symm,←hh];simp
    exact (hi.eventually (continuousAt_fst.fst.eventually_const_lt hh)).mono fun _ h=>h.le
  have hf:∀ᶠt in 𝓝 (0:ℝ),0≤c (u-t • z):=by
    rcases h.2.2.1.eq_or_lt with hh|hh
    · exact Eventually.of_forall fun t=>by change 0≤c u-t*c z;rw [hc hh.symm,←hh];simp
    exact (hi.eventually (continuousAt_snd.fst.eventually_const_lt hh)).mono fun _ h=>h.le
  exact (hi.eventually h.1.near).and (he.and (hf.and (hi.eventually (ratio.continuousAt.eventually_const_lt h.2.2.2))))
theorem Colour.blank (h:Colour u):Blank (model u):=by
  by_contra hn
  have hr:=home h.1
  obtain ⟨K,hg,hk⟩:=anchored hr rot hn
  have hs:Spark (model u) K:=lit hg trace hr.det (first.symm ▸ h.2.2.2)
  have hp (z:Data) (r:ℝ) (hc:Current (model u) (delta z) (pose (torsion u z r) r) K)
      (ha:a u=0→a z=0) (hb:c u=0→c z=0):False:=by
    have hf:=Zeros.finite (leading_of_good_infinity hr.inf) hr.simple
    obtain ⟨V,hV⟩:=hc.lift hg hr.simple hf
    have ht:∀ᶠt in 𝓝 (0:ℝ),0<t→Fall (model (u-t • z)):=by
      have hc:ContinuousAt (fun t:ℝ=>(t,delta z)) 0:=by fun_prop
      filter_upwards [hc.eventually (hV.fall hg hf hs)] with t ht h₁
      rw [←travel] at ht;exact ht h₁ good
    obtain ⟨t,ht,hc,hv⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
      (((h.family ha hb).and ht).filter_mono nhdsWithin_le_nhds)).exists
    exact hc.safe (hv ht)
  by_cases ha:∃p∈rim K,vel (model u) p=0 ∧ p.2=0
  · obtain ⟨p,ha,hh,hy⟩:=ha
    have hz:a u=0:=by by_contra hn;exact hg.nonzero ha.1 (no_flat hn hh (trace.trans hy))
    have hz':c u≠0:=by have hs:=h.2.2.2;unfold score at hs;rw [hz,zero_add] at hs;exact hs.ne'
    have hh':∀q∈rim K,vel (model u) q=0→q.2=0:=by
      intro q hq he;rw [Rotor.unique hg hk h.1 h.2.2.2.ne' hq.1 ha.1 he hh];exact hy
    exact hp _ _ (vertical hg hh') (fun _=>rfl) (fun he=>(hz' he).elim)
  have ht:∃t,∀p∈rim K,vel (model u) p=0→p.1=t*p.2 ∧ p.2≠0:=by
    by_cases he:∃p∈rim K,vel (model u) p=0
    · obtain ⟨p,hp,hh⟩:=he
      have hy:p.2≠0:=fun hn=>ha ⟨p,hp,hh,hn⟩
      refine ⟨p.1/p.2,fun q hq he=>?_⟩
      rw [Rotor.unique hg hk h.1 h.2.2.2.ne' hq.1 hp.1 he hh];exact ⟨(div_mul_cancel₀ _ hy).symm,hy⟩
    exact ⟨0,fun p hp hh=>(he ⟨p,hp,hh⟩).elim⟩
  obtain ⟨t,ht⟩:=ht
  rcases h.2.1.eq_or_lt with he|he
  · have hc:c u≠0:=by have hs:=h.2.2.2;unfold score at hs;rw [←he,zero_add] at hs;exact hs.ne'
    exact hp _ _ (axis_go hg ht (fun _=>stand_cost he.symm hc)) (fun _=>rfl) (fun he=>(hc he).elim)
  exact hp _ _ (axis_both (s:=0) hg ht he (fun _=>plus_cost)) (fun h=>(he.ne' h).elim)
    (fun h=>by change 3*a u*(t*0)^2-c u=0;rw [h];ring)
end Data
end Chambers.Portico

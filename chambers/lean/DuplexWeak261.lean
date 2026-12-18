import DuplexNarrow261
import WeakSingle261

/-! Weak-focus exclusion in the presence of a companion source uses
only the corresponding same-sign test on nearby strong fields. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tests
open FourCycles (Field Orbit Surrounds)
variable {F : Field} {m : Plane}

theorem Clean.belongs (h : Clean F m) (hm : F.eval m=0)
    {Γ : Orbit} (hp : F.PeriodicOrbit Γ) (he : Surrounds Γ m) : Γ ∈ F.nest m := by
  obtain ⟨u⟩ := FourCycles.Retention.section_exists hp
  have hh : F.hyperbolic Γ := ⟨_,_,u.return_at hp,h _ he _ _ (u.return_at hp)⟩
  refine ⟨(u.cycle_iff_isolated hp).mpr ?_,hm,he⟩
  have hd := u.disp_simple hh
  exact (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne hd
end Chambers.Tests

namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f g : Coeff} {p : Plane} {K : Set Plane}
theorem Usable.same (h : Usable f) (hs : vel f 0=0) (ht : tr f 0≠0)
    (ho : Tests.Uniform f 0) : noPair f := by
  by_contra hn
  have hb : Tests.Robust f 0 := by
    intro G _ _ hh
    exact (hn (fun H hH J hJ => (hh _ hH.1 hH.2).symm.trans (hh _ hJ.1 hJ.2))).elim
  obtain ⟨A,u,g,_,hp,hg,hq,hd,hp',hj,hm⟩ := h
  have hpolar : 1+2*g 3≠0 := by intro he; apply hp';linarith only [he]
  have hz : vel g (act A 0+u)=0 := by rw [hp.forward,hs,act_zero]
  have ht' := (hp.eigenvalues 0).1.trans_ne ht
  have hh := Tests.rect_clean hg hq hd hj hpolar hm hz ht' (hb.push hp)
  have hc := Tests.Clean.unpush hp hh
  have hh := Tests.rect_uniform hg hq hd hj hpolar hm hz ht' (ho.push hp)
  have hu := Tests.Narrow.unpush hp hh
  apply hn
  intro G hG H hH
  have hz := (field_eval _ _).trans hs
  exact hu (hc.belongs hz hG.1 hG.2) (hc.belongs hz hH.1 hH.2)

theorem same_testable (hs : SimpleZeros f) (hi : ¬badInfinity f) (hd : 0<det f 0)
    (hn : p≠0) (hz : vel f p=0) (he : 0<det f p) (ht : 0<tr f p) : Testable f := by
  have hl := leading_of_good_infinity hi
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hs
  have hc := (continuousAt_id.prodMk (hb p hz).continuous).tendsto
  rw [(hb p hz).start] at hc
  have hr := (hb p hz).continuous.tendsto
  rw [(hb p hz).start] at hr
  filter_upwards [hbij,hc.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt ht),
    hc.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt he),hr.eventually (eventually_ne_nhds hn),
    nearby hl hs hd] with g hg ht he hn hd hplus hu
  exact hu.same hplus.1 hplus.2.ne' ⟨hd.2,b p g,hn.symm,hg.1 hz,he,mul_pos ht hplus.2⟩

theorem Testable.remove (h : Testable f) (hK : Guard f K) (hs : SimpleZeros f) (hd : 0<det f 0)
    (ht : 0≤tr f 0) (hi : ¬badInfinity f) (hl : leadingTag f=0) (ha : angularTag f=1)
    (hbirth : ∃ᶠ d in 𝓝[>] (0:ℝ), ∃ G, (field (bias f (2*d))).PeriodicOrbit G ∧ G ⊆ inner K) : False := by
  have hu := leading_of_good_infinity hi
  have hnear : ∀ᶠ g in 𝓝 f, Testable g ∧ LeadingRegular g ∧ leadingTag g=0 ∧ angularTag g=1 ∧
      ¬badInfinity g ∧ SimpleZeros g ∧ 0<det g 0 := by
    filter_upwards [eventually_eventually_nhds.mpr h,Zeros.leading_persists hu,Hopf.angular_persists hi,
      good_infinity_persists hi,Zeros.simple_persists hu hs, nearby hu hs hd] with g h he ha' hi hs hd
    exact ⟨h,he.1,he.2.trans hl,ha'.trans ha,hi,hs,hd.2⟩
  have h₁ : ∀ᶠ d in 𝓝[>] (0:ℝ), Testable (bias f d) ∧ LeadingRegular (bias f d) ∧
      leadingTag (bias f d)=0 ∧ angularTag (bias f d)=1 ∧ ¬badInfinity (bias f d) ∧
      SimpleZeros (bias f d) ∧ 0<det (bias f d) 0 := by
    simpa only [one_mul] using (bias_limit f 1).eventually hnear
  have h₂ := (bias_limit f 2).eventually (nearby hu hs hd)
  obtain ⟨d,⟨G,hG,hsub⟩,⟨h,hl,h₁,h₂',hi,hs',hd⟩,⟨_,hd'⟩,hp⟩ :=
    (hbirth.and_eventually (h₁.and (h₂.and self_mem_nhdsWithin))).exists
  change 0<d at hp
  have hv := (hK.strict_inner (mul_pos (by norm_num : (0:ℝ)<2) hp).ne' hG (hsub.trans subset_closure)).2
  have hg := periodic_guard (hK.toRotor.biased _) hd' hG hv
  have ht' : 0<tr (bias f d) 0 := by rw [bias_tr];linarith only [hp,ht]
  have hpair := two_tilt hK hp hg (RegularRim.of_orbit hG) hsub ht' hd hl hs'
  have he : Tendsto (Wheel.tilt (bias f d)) (𝓝 (0:Plane)) (𝓝 (bias f d)) := by
    simpa only [tilt_base] using (tilt_cont (bias f d)).tendsto 0
  obtain ⟨v,hv,hn,hh⟩ := ((tilt_dense hi h₁ h₂').and_eventually (hpair.and (he.eventually h))).exists
  exact hn (hh ⟨((hK.toRotor.biased _).tilted _).base,(tilt_trace _ _).symm ▸ ht'⟩ hv)

theorem Testable.no_wall (ht : Testable f) (hK : Guard f K) (hs : SimpleZeros f)
    (hd : 0<det f 0) (hz : tr f 0=0) (hi : ¬badInfinity f) (hl : leadingTag f=0) (ha : angularTag f=1)
    (hf : Hopf.first f 0 < 0) : False := by
  apply ht.remove hK hs hd hz.ge hi hl ha
  apply Eventually.frequently
  filter_upwards [weak_birth hK.base hz hd (t:=2) (by linarith only [hf])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)] with d hd
  obtain ⟨G,hg,he⟩ := hd
  exact ⟨G,hg.1.1.1,he⟩

end Chambers.Node.Elliptic

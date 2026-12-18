import EllipticAccess261
import RadialGeneric261
import OneNarrow261

/-! Opposite traces give uniqueness in the generic chart. If
there are two periodic images, neither can be a unique neutral
contact, so both are isolated before applying the nest test. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f g : Coeff} {K : Set Plane}

def falling (f : Coeff) := ∀ p, vel f p=0 → p ≠ 0 → tr f p<0

theorem falling.near (h : falling f) (hs : Sole f) (hi : ¬badInfinity f) :
    ∀ᶠ g in 𝓝 f, vel g 0=0 → falling g := by
  have hl := leading_of_good_infinity hi
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hs.simple
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, p ≠ 0 → tr g (b p g)<0 := by
    apply (Zeros.finite hl hs.simple).eventually_all.mpr
    intro p hp
    by_cases he : p=0
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc := (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    rw [(hb p hp).start] at hc
    exact (hc.eventually (Zeros.tr_continuous.continuousAt.eventually_lt_const
      (h p hp he))).mono fun _ h _ => h
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto f
  filter_upwards [hh,hbij,ht.eventually (hb 0 hs.1).unique] with g hh hb he hg p hp hn
  obtain ⟨q,hq,rfl⟩ := hb.2.2 hp
  exact hh q hq (by rintro rfl;exact hn (he hg))

theorem Usable.narrow (h : Usable f) (hs : Sole f) (ht : tr f 0≠0)
    (ho : Tests.Opposed f 0) : noPair f := by
  by_contra hn
  have hb : Tests.Robust f 0 := by
    intro G _ _ hh
    exact (hn (fun H hH J hJ => (hh _ hH.1 hH.2).symm.trans (hh _ hJ.1 hJ.2))).elim
  obtain ⟨A,u,g,_,hp,hg,hq,hd,hp',hj,hm⟩ := h
  have hpolar : 1+2*g 3≠0 := by intro he; apply hp';linarith only [he]
  have hz : vel g (act A 0+u)=0 := by rw [hp.forward,hs.1,act_zero]
  have ht' := (hp.eigenvalues 0).1.trans_ne ht
  have hh := Tests.rect_clean hg hq hd hj hpolar hm hz ht' (hb.push hp)
  have hneg := (Tests.Clean.unpush hp hh).no_neutral hs.surrounds
  have hh := Tests.rect_narrow hg hq hd hj hpolar hm hz ht' (ho.push hp)
  have hu := Tests.Narrow.unpush hp hh
  apply hn
  intro G hG H hH
  exact hu ⟨Return.orbit_isolated hneg hG.1,(field_eval _ _).trans hs.1,hG.2⟩
    ⟨Return.orbit_isolated hneg hH.1,(field_eval _ _).trans hs.1,hH.2⟩

def Testable (f : Coeff) := ∀ᶠ g in 𝓝 f, g ∈ Hopf.plus → Usable g → noPair g

theorem falling.testable (h : falling f) (hs : Sole f) (hi : ¬badInfinity f) : Testable f := by
  filter_upwards [h.near hs hi,hs.near (leading_of_good_infinity hi)] with g ht hs hg hu
  exact hu.narrow (hs hg.1) hg.2.ne' (fun p hp hn => mul_neg_of_neg_of_pos (ht hg.1 p hp hn) hg.2)

theorem approached_testable (h : Hopf.approaches f g) (ho : (field f).cycles.encard ≤ 1) : Testable g := by
  filter_upwards [h] with y hj hp _
  have hu := hj hp
  have he := mk_eq_of_joined hu.joined_subtype
  have ht : (sphereOrbits f).encard = (sphereOrbits y).encard :=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent
  rw [sphere_count_eq (nonneutral hu.source_mem),sphere_count_eq (nonneutral hu.target_mem)] at ht
  have hv := encard_le_one_iff_subsingleton.mp (ht.symm.trans_le ho)
  exact fun _ hx _ hy => hv (Return.orbit_isolated (nonneutral hu.target_mem) hx.1)
    (Return.orbit_isolated (nonneutral hu.target_mem) hy.1)

theorem Testable.eliminate (h : Testable f) (hK : Guard f K) (hs : Sole f)
    (ht : 0≤tr f 0) (hi : ¬badInfinity f) (hl : leadingTag f=0) (ha : angularTag f=1)
    (hbirth : ∃ᶠ d in 𝓝[>] (0:ℝ), ∃ G, (field (bias f (2*d))).PeriodicOrbit G ∧ G ⊆ inner K) : False := by
  have hu := leading_of_good_infinity hi
  have hnear : ∀ᶠ g in 𝓝 f, Testable g ∧ LeadingRegular g ∧ leadingTag g=0 ∧ angularTag g=1 ∧
      ¬badInfinity g ∧ SimpleZeros g ∧ 0<det g 0 := by
    filter_upwards [eventually_eventually_nhds.mpr h,Zeros.leading_persists hu,Hopf.angular_persists hi,
      good_infinity_persists hi,Zeros.simple_persists hu hs.simple, nearby hu hs.simple hs.2.1] with g h he ha' hi hs hd
    exact ⟨h,he.1,he.2.trans hl,ha'.trans ha,hi,hs,hd.2⟩
  have h₁ : ∀ᶠ d in 𝓝[>] (0:ℝ), Testable (bias f d) ∧ LeadingRegular (bias f d) ∧
      leadingTag (bias f d)=0 ∧ angularTag (bias f d)=1 ∧ ¬badInfinity (bias f d) ∧
      SimpleZeros (bias f d) ∧ 0<det (bias f d) 0 := by
    simpa only [one_mul] using (bias_limit f 1).eventually hnear
  have h₂ := (bias_limit f 2).eventually (nearby hu hs.simple hs.2.1)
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

end Chambers.Node.Elliptic

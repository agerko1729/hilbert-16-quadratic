import SingleMode261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f : Coeff}
theorem falling.stays (h : falling f) (hs : SimpleZeros f) (h₀ : vel f 0=0) (hi : ¬badInfinity f) :
    ∀ᶠ g in 𝓝 f, vel g 0=0 → falling g := by
  have hl := leading_of_good_infinity hi
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hs
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, p ≠ 0 → tr g (b p g)<0 := by
    apply (Zeros.finite hl hs).eventually_all.mpr
    intro p hp
    by_cases he : p=0
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc := (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    rw [(hb p hp).start] at hc
    exact (hc.eventually (Zeros.tr_continuous.continuousAt.eventually_lt_const
      (h p hp he))).mono fun _ h _ => h
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto f
  filter_upwards [hh,hbij,ht.eventually (hb 0 h₀).unique] with g hh hb he hg p hp hn
  obtain ⟨q,hq,rfl⟩ := hb.2.2 hp
  exact hh q hq (by rintro rfl;exact hn (he hg))


theorem Usable.opposes (h : Usable f) (hs : vel f 0=0) (ht : tr f 0≠0)
    (ho : Tests.Opposed f 0) : noPair f := by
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
  have hh := Tests.rect_narrow hg hq hd hj hpolar hm hz ht' (ho.push hp)
  have hu := Tests.Narrow.unpush hp hh
  apply hn
  intro G hG H hH
  have hz := (field_eval _ _).trans hs
  exact hu (hc.belongs hz hG.1 hG.2) (hc.belongs hz hH.1 hH.2)


theorem falling.tests (h : falling f) (hs : SimpleZeros f) (h₀ : vel f 0=0) (hi : ¬badInfinity f) :
    Testable f := by
  filter_upwards [h.stays hs h₀ hi] with g ht hg hu
  exact hu.opposes hg.1 hg.2.ne' (fun p hp hn => mul_neg_of_neg_of_pos (ht hg.1 p hp hn) hg.2)
end Chambers.Node.Elliptic

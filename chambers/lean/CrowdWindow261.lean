import CrowdRail261
/-! Detection of double traps by marked periods. Uses the
window of SecWindow261 and the strict-order test of
SecPairStart261 in the isocount neighborhood. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane} {r : ℝ}
theorem Guard.window_all (h : Guard f K) (hp : (field f).PeriodicOrbit K)
    (hk : (field f).hyperbolic K) (hr : 0<r) (hm : Wheel.peg r∈rim K)
    {I : Set ℝ} (hi : IsOpen I) (he : r∈I) :
    ∀ᶠ g in 𝓝 f, g∈U → equalCounts (sizes g 0) → 0<det g 0 → Rotor g →
      ∃ s∈I, 0<s ∧ ∃ G, (field g).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 ∧ Wheel.peg s∈rim G := by
  let S := {p : Plane | p.2≠0 ∨ p.1<0 ∨ p.1∈I}
  have ho : IsOpen S := (isOpen_ne_fun continuous_snd continuous_const).union
    ((isOpen_lt continuous_fst continuous_const).union (hi.preimage continuous_fst))
  have hs : K⊆S := by
    intro p hx
    by_cases hy : p.2=0
    swap;exact .inl hy
    rcases lt_or_ge p.1 0 with ha|ha
    · exact .inr (.inl ha)
    have hv : 0<p.1 := ha.lt_of_ne (fun hh => h.nonzero hx (Prod.ext hh.symm hy))
    have hz : Wheel.peg p.1=p := Prod.ext rfl hy.symm
    have ht := peg_unique hv hr (hz.symm ▸ h.orbit_rim hp hx) hm
    exact .inr (.inr (ht.symm ▸ he))
  obtain ⟨_,_,_,hh⟩ := Capture.uniform hk hp ho hs
  filter_upwards [(physical_params.tendsto f).eventually hh] with g hg hU hS hD hR
  simp only [FourCycles.Flow.field_coefficients] at hg
  obtain ⟨G,hG,_,hx,_⟩ := hg
  obtain ⟨q,⟨hz,_⟩,hu,_⟩ := FourCycles.periodic_orbit_mark hG.1
  have hm := unique_of_equal hS (show occupied g q from ⟨G,Return.orbit_isolated (nonneutral hU) hG.1,hz,hu⟩)
  rw [hm] at hu
  have hB := periodic_guard hR hD hG.1 hu
  obtain ⟨s,hs,hr⟩ := hB.peg
  have he : s∈I := ((hx hr.1).resolve_left fun he => he rfl).resolve_left hs.not_gt
  exact ⟨s,he,hs,G,hG.1,hu,hr⟩

end Chambers.Wheel


namespace Chambers.CrowdPair.Route
open Chambers.Wheel Chambers.Affine
open Fence.Crowd (Doubled)
variable {L : Route} {t s x y : ℝ} {K H : Set Plane}
def localRow (f : Coeff) := f∈U ∧ equalCounts (sizes f 0)
theorem localRow.near {f : Coeff} (h : localRow f) (hz : vel f 0=0) :
    ∀ᶠ g in 𝓝 f,vel g 0=0 → localRow g := by
  have hc := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff=>(g,(0:Plane)))).tendsto f
  filter_upwards [Duet.Hyper.near_join h.1,hc.eventually (Capture.mark_constant h.1 hz)] with g hj hm hv
  have he : sizes g 0=sizes f 0 := hm hv
  exact ⟨hj.target_mem,he.symm ▸ h.2⟩

theorem ok_of_bands (ht : t∈L.interval) (h : Doubled (L.F t)) : L.Ok t := by
  obtain ⟨g,k,K,H,b⟩ := h.bands
  have hnear : ∀ᶠ u in 𝓝 t, u∈L.interval ∧ Bands (L.F u) g k K H := by
    filter_upwards [isOpen_Ioo.eventually_mem ht,(L.cont.tendsto t).eventually (b.near h.rotor)] with u hu hb
    exact ⟨hu,hb (L.rotor _ hu).base⟩
  obtain ⟨u,hu,ht',bu⟩ := ((eventually_mem_nhdsWithin (s:=Iio t)).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,hv,hv',bv⟩ := ((eventually_mem_nhdsWithin (s:=Ioi t)).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hfin (s) (hs : s∈L.interval) := Zeros.finite (leading_of_good_infinity (L.good _ hs)) (L.simple _ hs)
  obtain ⟨p,hp,hm,hp'⟩ := bu.point
  obtain ⟨G,hG,_,hg,hu'⟩ := bu.big.push_shell (L.rotor _ ht') bu.small bu.out.exits bu.push bu.inc
    (hfin _ ht') hm (fun e => inner_ne e hp) hp'
  obtain ⟨J,hJ,hj,hw'⟩ := bv.small.pull_orbit (L.rotor _ hv') bv.inc bv.pull (L.trace _ hv') (L.center _ hv') (hfin _ hv')
  obtain ⟨x,hx⟩ := L.crossing ht' hG hu'
  obtain ⟨y,hy⟩ := L.crossing hv' hJ hw'
  refine ⟨u,x,G,v,y,J,hx,hy,hu,hv,?_⟩
  by_contra! hn
  have he := inner_scale (hj hy.rim.1) ⟨(div_pos hx.positive hy.positive).le,(div_le_one hy.positive).mpr hn⟩
  rw [peg_scale,div_mul_cancel₀ _ hy.positive.ne'] at he
  exact hg hx.rim.1 he

theorem Crossing.near (h : L.Crossing t x K) (hR : localRow (L.F t)) (hk : (field (L.F t)).hyperbolic K)
    {I : Set ℝ} (hi : IsOpen I) (hx : x∈I) : ∀ᶠ u in 𝓝 t, ∃ r∈I, ∃ G, L.Crossing u r G := by
  have he := h.guard.window_all h.periodic hk h.positive h.rim hi hx
  filter_upwards [(L.cont.tendsto t).eventually he,isOpen_Ioo.eventually_mem h.ht,
    (L.cont.tendsto t).eventually (hR.near (L.rotor _ h.ht).base)] with u hu ht hh
  have hv := hh (L.rotor _ ht).base
  obtain ⟨r,hr,hp,G,hG,hb,hg⟩ := hu hv.1 hv.2 (L.center _ ht) (L.rotor _ ht)
  exact ⟨r,hr,G,ht,hp,hG,hb,hg⟩

theorem ordered_ok (h : L.Crossing t x K) (k : L.Crossing t y H)
    (hR : localRow (L.F t)) (ha : (field (L.F t)).hyperbolic K) (hb : (field (L.F t)).hyperbolic H) (he : y<x) : L.Ok t := by
  obtain ⟨c,hc,hc'⟩ := exists_between he
  obtain ⟨u,hu,r,hr,G,hG⟩ := ((eventually_mem_nhdsWithin (s:=Iio t)).and
    ((h.near hR ha isOpen_Ioi hc').filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,hv,s,hs,J,hJ⟩ := ((eventually_mem_nhdsWithin (s:=Ioi t)).and
    ((k.near hR hb isOpen_Iio hc).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,_,_,_,_,_,hG,hJ,hu,hv,lt_trans hs hr⟩

theorem ok_of_pair (ht : t∈L.interval) (hg : (field (L.F t)).PeriodicOrbit K)
    (hh : (field (L.F t)).PeriodicOrbit H) (hne : K≠H) (hK : FourCycles.Surrounds K 0) (hH : FourCycles.Surrounds H 0)
    (hR : localRow (L.F t)) (ha : (field (L.F t)).hyperbolic K) (hb : (field (L.F t)).hyperbolic H) : L.Ok t := by
  obtain ⟨x,h⟩ := L.crossing ht hg hK
  obtain ⟨y,k⟩ := L.crossing ht hh hH
  rcases lt_trichotomy y x with he|he|he
  · exact ordered_ok h k hR ha hb he
  · subst y; exact (hne (hg.eq_of_mem hh h.rim.1 k.rim.1)).elim
  exact ordered_ok k h hR hb ha he

theorem ok_of_count (ht : t∈L.interval) (hf : localRow (L.F t)) (h : (sizes (L.F t) 0).2=2) : L.Ok t := by
  have hn : ¬((field (L.F t)).nest 0).Subsingleton := by
    rw [←encard_le_one_iff_subsingleton]
    change ¬(sizes (L.F t) 0).2≤1
    rw [h];norm_num
  obtain ⟨G,hG,H,hH,hne⟩ := Set.not_subsingleton_iff.mp hn
  exact ok_of_pair ht hG.1.1 hH.1.1 hne hG.2.2 hH.2.2 hf (Return.orbit_hyperbolic (nonneutral hf.1) hG.1.1)
    (Return.orbit_hyperbolic (nonneutral hf.1) hH.1.1)


theorem Ok.same (h : L.Ok t) (k : L.Ok s) : JoinedIn U (L.F t) (L.F s) := by
  have aux {t s : ℝ} (h : L.Ok t) (k : L.Ok s) (ht : t≤s) : JoinedIn U (L.F t) (L.F s) := by
    have hp := ((convex_Icc (𝕜:=ℝ) t s).isPathConnected (nonempty_Icc.mpr ht)).image L.cont
    apply (hp.joinedIn _ (mem_image_of_mem _ (left_mem_Icc.mpr ht)) _ (mem_image_of_mem _ (right_mem_Icc.mpr ht))).mono
    rintro _ ⟨u,hu,rfl⟩;exact (h.between k hu).double.regular
  rcases le_total t s with ht|ht
  · exact aux h k ht
  exact (aux k h ht).symm

end Chambers.CrowdPair.Route

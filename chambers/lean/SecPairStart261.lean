import SecLane261

/-! The terminal interval criterion is equivalent to an
open double trap. Any field with two hyperbolic periodic
images in such a rotation family passes the criterion. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Route
open Chambers.Wheel Chambers.Affine Node.Elliptic
variable {L : Route} {t s x y : ℝ} {K H : Set Plane}

theorem ok_of_bands (ht : t∈L.interval) (h : DoubleTrap (L.F t)) : L.Ok t := by
  obtain ⟨g,k,K,H,b⟩ := h.bands
  have hnear : ∀ᶠ u in 𝓝 t, u∈L.interval ∧ Bands (L.F u) g k K H := by
    filter_upwards [isOpen_Ioo.eventually_mem ht,(L.cont.tendsto t).eventually (b.near h.rotor)] with u hu hb
    exact ⟨hu,hb (L.sole _ hu).1⟩
  obtain ⟨u,hu,ht',bu⟩ := ((eventually_mem_nhdsWithin (s:=Iio t)).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,hv,hv',bv⟩ := ((eventually_mem_nhdsWithin (s:=Ioi t)).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hfin (s) (hs : s∈L.interval) := Zeros.finite (leading_of_good_infinity (L.good _ hs)) (L.sole _ hs).simple
  obtain ⟨p,hp,hm,hp'⟩ := bu.point
  obtain ⟨G,hG,_,hg,_⟩ := bu.big.push_shell (L.rotor _ ht') bu.small bu.out.exits bu.push bu.inc
    (hfin _ ht') hm (fun e => inner_ne e hp) hp'
  obtain ⟨J,hJ,hj,_⟩ := bv.small.pull_orbit (L.rotor _ hv') bv.inc bv.pull (L.trace _ hv') (L.sole _ hv').2.1 (hfin _ hv')
  obtain ⟨x,hx⟩ := L.crossing ht' hG
  obtain ⟨y,hy⟩ := L.crossing hv' hJ
  refine ⟨u,x,G,v,y,J,hx,hy,hu,hv,?_⟩
  by_contra! hn
  have he := inner_scale (hj hy.rim.1) ⟨(div_pos hx.positive hy.positive).le,(div_le_one hy.positive).mpr hn⟩
  rw [peg_scale,div_mul_cancel₀ _ hy.positive.ne'] at he
  exact hg hx.rim.1 he

theorem Crossing.near (h : L.Crossing t x K) (hk : (field (L.F t)).hyperbolic K)
    {I : Set ℝ} (hi : IsOpen I) (hx : x∈I) : ∀ᶠ u in 𝓝 t, ∃ r∈I, ∃ G, L.Crossing u r G := by
  have he := h.guard.window h.periodic hk h.positive h.rim hi hx
  filter_upwards [(L.cont.tendsto t).eventually he,isOpen_Ioo.eventually_mem h.ht] with u hu ht
  obtain ⟨r,hr,hp,G,hG,_,hg⟩ := hu (L.sole _ ht) (L.rotor _ ht)
  exact ⟨r,hr,G,ht,hp,hG,hg⟩

theorem ordered_ok (h : L.Crossing t x K) (k : L.Crossing t y H)
    (ha : (field (L.F t)).hyperbolic K) (hb : (field (L.F t)).hyperbolic H) (he : y<x) : L.Ok t := by
  obtain ⟨c,hc,hc'⟩ := exists_between he
  obtain ⟨u,hu,r,hr,G,hG⟩ := ((eventually_mem_nhdsWithin (s:=Iio t)).and
    ((h.near ha isOpen_Ioi hc').filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,hv,s,hs,J,hJ⟩ := ((eventually_mem_nhdsWithin (s:=Ioi t)).and
    ((k.near hb isOpen_Iio hc).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,_,_,_,_,_,hG,hJ,hu,hv,lt_trans hs hr⟩

theorem ok_of_pair (ht : t∈L.interval) (hg : (field (L.F t)).PeriodicOrbit K)
    (hh : (field (L.F t)).PeriodicOrbit H) (hne : K≠H)
    (ha : (field (L.F t)).hyperbolic K) (hb : (field (L.F t)).hyperbolic H) : L.Ok t := by
  obtain ⟨x,h⟩ := L.crossing ht hg
  obtain ⟨y,k⟩ := L.crossing ht hh
  rcases lt_trichotomy y x with he|he|he
  · exact ordered_ok h k ha hb he
  · subst y; exact (hne (hg.eq_of_mem hh h.rim.1 k.rim.1)).elim
  exact ordered_ok k h hb ha he

theorem ok_of_count (ht : t∈L.interval) (hf : L.F t∈U) (h : (sizes (L.F t) 0).2=2) : L.Ok t := by
  have hn : ¬((field (L.F t)).nest 0).Subsingleton := by
    rw [←encard_le_one_iff_subsingleton]
    change ¬(sizes (L.F t) 0).2≤1
    rw [h];norm_num
  obtain ⟨G,hG,H,hH,hne⟩ := Set.not_subsingleton_iff.mp hn
  exact ok_of_pair ht hG.1.1 hH.1.1 hne (Return.orbit_hyperbolic (nonneutral hf) hG.1.1)
    (Return.orbit_hyperbolic (nonneutral hf) hH.1.1)

theorem Ok.same {f : Coeff} (h : L.Ok t) (k : L.Ok s) (hf : Related f (L.F t)) :
    Related f (L.F s) := by
  have hh : ∀ a∈L.F '' Icc (min t s) (max t s), DoubleTrap a := by
    rintro _ ⟨u,hu,rfl⟩
    rcases le_total t s with ht|ht
    · rw [min_eq_left ht,max_eq_right ht] at hu; exact (h.between k hu).double
    rw [min_eq_right ht,max_eq_left ht] at hu;exact (k.between h hu).double
  exact hf.double_wall (isPreconnected_Icc.image _ L.cont.continuousOn) hh
    (mem_image_of_mem _ ⟨min_le_left ..,le_max_left ..⟩) (mem_image_of_mem _ ⟨min_le_right ..,le_max_right ..⟩)

end Chambers.SecPair.Route

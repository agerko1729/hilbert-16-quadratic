import InletGerm261

/-! The terminal interval criterion is equivalent to an
open double trap. Any field with two hyperbolic periodic
images in such a rotation family passes the criterion. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet.Route
open Chambers.Wheel Chambers.Affine Node.Elliptic
variable {L : Route} {t s x y : ℝ} {K H : Set Plane}

theorem ok_of_bands (ht : t∈L.interval) (h : Double (L.F t)) : L.Ok t := by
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
  obtain ⟨G,hG,_,hg,hgs⟩ := bu.big.push_shell (L.rotor _ ht') bu.small bu.out.exits bu.push bu.inc
    (hfin _ ht') hm (fun e => inner_ne e hp) hp'
  obtain ⟨J,hJ,hj,hjs⟩ := bv.small.pull_orbit (L.rotor _ hv') bv.inc bv.pull (L.trace _ hv') (L.center _ hv') (hfin _ hv')
  obtain ⟨x,hx⟩ := L.crossing ht' hG hgs
  obtain ⟨y,hy⟩ := L.crossing hv' hJ hjs
  refine ⟨u,x,G,v,y,J,hx,hy,hu,hv,?_⟩
  by_contra! hn
  have he := inner_scale (hj hy.rim.1) ⟨(div_pos hx.positive hy.positive).le,(div_le_one hy.positive).mpr hn⟩
  rw [peg_scale,div_mul_cancel₀ _ hy.positive.ne'] at he
  exact hg hx.rim.1 he

theorem Crossing.near (hf : L.F t∈U) (h₂ : (sizes (L.F t) 0).2=2) (h : L.Crossing t x K) (hk : (field (L.F t)).hyperbolic K)
    {I : Set ℝ} (hi : IsOpen I) (hx : x∈I) : ∀ᶠ u in 𝓝 t, ∃ r∈I, ∃ G, L.Crossing u r G := by
  have he := Spoke.window h.guard h.periodic hk h.positive h.rim hi hx
  have hh := ((L.cont.tendsto t).prodMk_nhds tendsto_const_nhds).eventually (Capture.mark_constant hf (L.rotor _ h.ht).base)
  filter_upwards [(L.cont.tendsto t).eventually he,isOpen_Ioo.eventually_mem h.ht,hh] with u hu ht hv
  have hz := (L.rotor _ ht).base
  have hD := Spoke.by_count ((congrArg Prod.snd (hv hz)).trans h₂)
  obtain ⟨r,hr,hp,G,hG,_,hg⟩ := hu (fun _ he => hD.covers hz (L.center _ ht) (L.trace _ ht).ne'
    (L.good _ ht) (L.lead _ ht) he) (L.center _ ht) (L.rotor _ ht)
  exact ⟨r,hr,G,ht,hp,hG,hg⟩

theorem ordered_ok (hf : L.F t∈U) (h₂ : (sizes (L.F t) 0).2=2) (h : L.Crossing t x K) (k : L.Crossing t y H)
    (ha : (field (L.F t)).hyperbolic K) (hb : (field (L.F t)).hyperbolic H) (he : y<x) : L.Ok t := by
  obtain ⟨c,hc,hc'⟩ := exists_between he
  obtain ⟨u,hu,r,hr,G,hG⟩ := ((eventually_mem_nhdsWithin (s:=Iio t)).and
    ((h.near hf h₂ ha isOpen_Ioi hc').filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,hv,s,hs,J,hJ⟩ := ((eventually_mem_nhdsWithin (s:=Ioi t)).and
    ((k.near hf h₂ hb isOpen_Iio hc).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,_,_,_,_,_,hG,hJ,hu,hv,lt_trans hs hr⟩

theorem ok_of_count (ht : t∈L.interval) (hf : L.F t∈U) (h₂ : (sizes (L.F t) 0).2=2) : L.Ok t := by
  obtain ⟨G,H,hg,hgs,hh,hhs,hne⟩ := Spoke.by_count h₂
  have ha := Return.orbit_hyperbolic (nonneutral hf) hg
  have hb := Return.orbit_hyperbolic (nonneutral hf) hh
  obtain ⟨x,h⟩ := L.crossing ht hg hgs
  obtain ⟨y,k⟩ := L.crossing ht hh hhs
  rcases lt_trichotomy y x with he|he|he
  · exact ordered_ok hf h₂ h k ha hb he
  · subst y; exact (hne (hg.eq_of_mem hh h.rim.1 k.rim.1)).elim
  exact ordered_ok hf h₂ k h hb ha he

theorem Ok.same {f : Coeff} (h : L.Ok t) (k : L.Ok s) (hf : Related f (L.F t)) :
    Related f (L.F s) := by
  have hh : ∀ a∈L.F '' Icc (min t s) (max t s), Double a := by
    rintro _ ⟨u,hu,rfl⟩
    rcases le_total t s with ht|ht
    · rw [min_eq_left ht,max_eq_right ht] at hu; exact (h.between k hu).double
    rw [min_eq_right ht,max_eq_left ht] at hu;exact (k.between h hu).double
  exact Double.wall hf (isPreconnected_Icc.image _ L.cont.continuousOn) hh
    (mem_image_of_mem _ ⟨min_le_left ..,le_max_left ..⟩) (mem_image_of_mem _ ⟨min_le_right ..,le_max_right ..⟩)

end Chambers.Sct.Inlet.Route

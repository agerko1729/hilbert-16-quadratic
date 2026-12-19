import InletStrike261
import InletCarry261
import InletRecover261

/-! If no reversed crossings occur, all crossings are
nonexpanding and each extends to a larger radius. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet.Route
open Wheel
variable {L : Route} {t s x y : ℝ} {K H : Set Plane}

theorem Crossing.ordered (h : L.Crossing t x K) (k : L.Crossing s y H)
    (hn : ¬L.Works) (ht : t<s) : x≤y := by
  by_contra! hx
  obtain ⟨u,hu,hu'⟩ := exists_between ht
  exact hn ⟨u,_,_,_,_,_,_,h,k,hu,hu',hx⟩

private theorem Crossing.bridge (h : L.Crossing t x K) {P : ℝ × ℝ → ℝ}
    (hp : ∀ᶠ w in 𝓝 (t,x), ContinuousAt P w ∧ 0<P w ∧ L.hit w.1 w.2 (P w)) :
    ∀ᶠ y in 𝓝 x, ∃ v G, L.Crossing v y G ∧ (y<P (t,y) → v<t) := by
  obtain ⟨W,hW,V,hV,hWV⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hW (Ioo_mem_nhds h.ht.1 h.ht.2))
  obtain ⟨s,hs,hs'⟩ := exists_between hab.1
  obtain ⟨u,hu,hu'⟩ := exists_between hab.2
  have h₁ (v) (hv : v∈Icc s u) := hsub ⟨hs.trans_le hv.1,hv.2.trans_lt hu'⟩
  have h₂ (v y) (hv : v∈Icc s u) (hy : y∈V) :=
    hWV (show (v,y)∈W ×ˢ V from ⟨(h₁ v hv).1,hy⟩)
  have hvs : s∈Icc s u := ⟨le_rfl,(hs'.trans hu).le⟩
  have hvu : u∈Icc s u := ⟨hvs.2,le_rfl⟩
  have hsx := h₂ _ _ hvs (mem_of_mem_nhds hV)
  have hux := h₂ _ _ hvu (mem_of_mem_nhds hV)
  have hleft := h.left (h₁ s hvs).2 hs' hsx.2.2
  have hright := h.right (h₁ u hvu).2 hu hux.2.2 hux.2.1
  have css : ContinuousAt (fun y => P (s,y)) x :=
    hsx.1.comp (continuousAt_const.prodMk continuousAt_id)
  have cuu : ContinuousAt (fun y => P (u,y)) x :=
    hux.1.comp (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [hV,Ioi_mem_nhds h.positive,
    css.eventually_lt continuousAt_id hleft,continuousAt_id.eventually_lt cuu hright] with y hy hyI hsy huy
  have claim (w : ℝ) (hw : w∈Icc s u) (hw' : y<P (w,y)) :
      ∃ v G, L.Crossing v y G ∧ v<w := by
    have c : ContinuousOn (fun v => P (v,y)) (Icc s w) := fun v hv =>
      ((h₂ _ _ ⟨hv.1,hv.2.trans hw.2⟩ hy).1.comp (f := fun v => (v,y))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hw.1 c ⟨hsy.le,hw'.le⟩
    change P (v,y)=y at he
    have hm : v∈Icc s u := ⟨hv.1,hv.2.trans hw.2⟩
    have hh : L.hit v y (P (v,y)) := (h₂ v y hm hy).2.2
    rw [he] at hh
    obtain ⟨G,hG⟩ := hit.cross (h₁ v hm).2 hyI hh
    exact ⟨v,G,hG,hv.2.lt_of_ne (by rintro rfl;exact hw'.ne' he)⟩
  by_cases hr : y<P (t,y)
  · obtain ⟨v,G,hG,hv⟩ := claim t ⟨hs'.le,hu.le⟩ hr
    exact ⟨v,G,hG,fun _ => hv⟩
  obtain ⟨v,G,hG,_⟩ := claim u hvu huy
  exact ⟨v,G,hG,fun h => (hr h).elim⟩

theorem Crossing.extend (h : L.Crossing t x K) (hn : ¬L.Works) :
    (∃ v y G, L.Crossing v y G ∧ t≤v ∧ x<y) ∧
    ∀ S : Set Space, Lift.up '' K ⊆ S → Limit.Inlet.pointed S (L.F t) (Lift.up (peg x)) := by
  obtain ⟨P,hP,hnear⟩ := h.local_return
  have hi : ∀ᶠ y in 𝓝[>] x, (∃ v G, L.Crossing v y G ∧ t≤v ∧ x<y) ∧ P (t,y)≤y := by
    filter_upwards [(h.bridge hnear).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
    obtain ⟨v,G,k,hk⟩ := hy
    have ht : t≤v := le_of_not_gt fun hm => (k.ordered h hn hm).not_gt hy'
    exact ⟨⟨v,G,k,ht,hy'⟩,le_of_not_gt fun hr => ht.not_gt (hk hr)⟩
  constructor
  · obtain ⟨y,⟨v,G,hv⟩,_⟩ := hi.exists
    exact ⟨v,y,G,hv⟩
  obtain ⟨z,T,hz,hK,hp⟩ := h.lift
  intro S hS
  refine ⟨z,T,hz,?_,hp,?_⟩
  swap
  · rintro _ ⟨u,rfl⟩
    exact hS ⟨affine (z u), by rw [←hK];exact mem_range_self u,
      Lift.up_affine (hz.toTrajectory.mem u) (hz.interior u)⟩
  have he := Return.multiplier hz (hK.symm ▸ hP)
  rw [←he]
  by_contra! hd
  obtain ⟨_,hfix,hc,_⟩ := hP
  have hm := ((hc.differentiableAt (by norm_num)).hasDerivAt.sub (hasDerivAt_id' x)).deriv
  have hh : 0<deriv (fun y => P (t,y)-y) x := hm.symm ▸ sub_pos.mpr hd
  obtain ⟨y,hy,hinc⟩ := (hi.and (rising_sign hh (sub_eq_zero.mpr hfix)).1).exists
  exact hy.2.not_gt (sub_pos.mp hinc)

end Chambers.Sct.Inlet.Route

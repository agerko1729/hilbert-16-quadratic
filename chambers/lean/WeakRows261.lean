import WeakGlobal261

/-! Sign conventions and chamber labels for births at a unique weak zero. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open Chambers.Affine
variable {f g : Coeff} {p : Plane} {s d : ℝ} {Q : ℕ∞ × ℕ∞ → Prop}

theorem angular_persists (hi : ¬badInfinity f) : ∀ᶠ g in 𝓝 f, angularTag g = angularTag f := by
  have hn := ((infinity_regular_iff _).mp hi).2
  change ∀ᶠ g in 𝓝 f, (if 0 < delta g then 3 else 1) = (if 0 < delta f then 3 else 1)
  rcases lt_or_gt_of_ne hn with ht|ht
  · filter_upwards [continuous_delta.continuousAt.eventually_lt_const ht] with g hg
    simp [ht.not_gt,hg.not_gt]
  · filter_upwards [continuous_delta.continuousAt.eventually_const_lt ht] with g hg
    simp [ht,hg]

def lifted (f : Coeff) : Profile :=
  (angularTag f,(Zeros.saddles f).ncard,(Zeros.sources f).ncard+1,(Zeros.sinks f).ncard)

private theorem restrict_count {A B X Y : Set Plane} {u : Plane → Plane} (hu : BijOn u A B)
    (hx : X ⊆ A) (hy : Y ⊆ B) (h : ∀ x ∈ A, u x ∈ Y ↔ x ∈ X) : Y.ncard = X.ncard := by
  have hb : BijOn u X Y := by
    refine ⟨fun x he => (h x (hx he)).2 he,hu.2.1.mono hx,?_⟩
    intro y he
    obtain ⟨x,hx,rfl⟩ := hu.2.2 (hy he)
    exact ⟨x,(h x hx).1 he,rfl⟩
  exact hb.ncard_eq.symm

theorem Clean.profile (h : Clean f p) :
    ∀ᶠ w : Coeff × Plane in 𝓝 (f,p), vel w.1 w.2 = 0 → 0 < tr w.1 w.2 →
      Chambers.profile w.1 = lifted f := by
  have hl := leading_of_good_infinity h.infinite
  have hfin := Zeros.finite hl h.simple
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl h.simple
  have hk (q) (hq : q ∈ zeros f) : ∀ᶠ g in 𝓝 f, q ≠ p →
      (b q g ∈ Zeros.sources g ↔ q ∈ Zeros.sources f) ∧
      (b q g ∈ Zeros.sinks g ↔ q ∈ Zeros.sinks f) := by
    by_cases he : q = p
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hh := hb q hq
    have ht : Tendsto (fun g => (g,b q g)) (𝓝 f) (𝓝 (f,q)) := by
      simpa only [id_eq,hh.start] using (continuousAt_id.prodMk hh.continuous).tendsto
    have ha := Zeros.det_continuous.continuousAt (x:=(f,q))
    have hr := Zeros.tr_continuous.continuousAt (x:=(f,q))
    rcases lt_or_gt_of_ne (h.simple q hq) with hd|hd
    · filter_upwards [ht.eventually (ha.eventually_lt_const hd)] with g hg _
      change det g (b q g) < 0 at hg
      simp [Zeros.sources,Zeros.sinks,hd.not_gt,hg.not_gt]
    have he' : tr f q ≠ 0 := fun ht => he (h.only q hq hd ht)
    have hm : ∀ᶠ g in 𝓝 f, b q g ∈ zeros g := hbij.mono fun _ h => h.1 hq
    have hd' : ∀ᶠ g in 𝓝 f, 0 < det g (b q g) := ht.eventually (ha.eventually_const_lt hd)
    rcases lt_or_gt_of_ne he' with hs|hs
    · filter_upwards [hm,hd',ht.eventually (hr.eventually_lt_const hs)] with g hg hdg hsg _
      change tr g (b q g) < 0 at hsg
      simp [Zeros.sources,Zeros.sinks,hq,hd,hs,hs.not_gt,hg,hdg,hsg,hsg.not_gt]
    · filter_upwards [hm,hd',ht.eventually (hr.eventually_const_lt hs)] with g hg hdg hsg _
      change 0 < tr g (b q g) at hsg
      simp [Zeros.sources,Zeros.sinks,hq,hd,hs,hs.not_gt,hg,hdg,hsg,hsg.not_gt]
  have hz : p ∈ zeros f := h.zero
  have hd := hbij.and (hfin.eventually_all.mpr hk)
  have hm := (angular_persists h.infinite).and (Zeros.saddles_persist hl h.simple)
  filter_upwards [(continuous_fst.tendsto (f,p)).eventually (hd.and hm),
    (hb p hz).unique,Zeros.det_continuous.continuousAt.eventually_const_lt h.positive]
    with w hw he hd hzero htr
  obtain ⟨⟨hm,hk⟩,ha,hs⟩ := hw
  have hi : (Zeros.sources w.1).ncard = (insert p (Zeros.sources f)).ncard := by
    apply restrict_count hm (insert_subset hz fun _ h => h.1) (fun _ h => h.1)
    intro x hx
    by_cases hxp : x = p
    · subst x
      rw [he hzero]
      exact iff_of_true ⟨hzero,hd,htr⟩ (mem_insert _ _)
    simpa only [mem_insert_iff,hxp,false_or] using (hk _ hx hxp).1
  have hn : p ∉ Zeros.sources f := by simp [Zeros.sources,h.trace]
  rw [ncard_insert_of_notMem hn (hfin.subset fun _ h => h.1)] at hi
  have hj : (Zeros.sinks w.1).ncard = (Zeros.sinks f).ncard := by
    apply restrict_count hm (fun _ h => h.1) (fun _ h => h.1)
    intro x hx
    by_cases hxp : x = p
    · subst x
      rw [he hzero]
      simp [Zeros.sinks,h.trace,htr.not_gt]
    exact (hk _ hx hxp).2
  exact Prod.ext ha (Prod.ext hs (Prod.ext hi hj))

def row (y : sourceFields s Q) := (Chambers.profile y,sizes y 0)

theorem center_row {f : Coeff} {p : Plane} (hf : f ∈ U) (hp : occupied f p)
    (ht : 0 < tr f p) (hc : CW f p) (hs : sigma f = s) (hQ : Q (sizes f p)) :
    ∃ y : sourceFields s Q, row y = (Chambers.profile f,sizes f p) := by
  have hj := center_joined hf ht
  have he := sizes_center ht
  have hm : center f p ∈ sourceFields s Q := by
    refine ⟨hj.target_mem,(sigma_joined hj).symm.trans hs,
      center_spec (occupied_focus hp).1 ht,hc.center ht,?_ ,?_⟩
    · exact occupied_iff.2 (he ▸ occupied_iff.1 hp)
    · exact he ▸ hQ
  exact ⟨⟨_,hm⟩,Prod.ext (profile_eq (mk_eq_of_joined hj.joined_subtype)).symm he.symm⟩

theorem Clean.row (h : Clean f p) (hlocal : Local f p d) (hd : d < 0)
    (ha : 0 < (jac f p).2.1) (hs : sigma f = s) :
    ∃ y : sourceFields s equalCounts, Hopf.row y = (lifted f,1,1) := by
  obtain ⟨t,⟨hf,ht,hc,hi⟩,hm⟩ :=
    ((h.source_side hlocal hd ha).and ((detune_limit f p).eventually h.profile)).exists
  have he : Chambers.profile (detune f p t) = lifted f :=
    hm ((detune_zero _ _ _).trans h.zero) ht
  have hp := occupied_iff.2 (show (sizes (detune f p t) p).2 ≠ 0 by rw [hi]; norm_num)
  obtain ⟨y,hy⟩ := center_row hf hp ht hc ((detune_tags _ _ _).1.trans hs)
    (show equalCounts (sizes (detune f p t) p) by rw [hi]; rfl)
  exact ⟨y,hy.trans (Prod.ext he hi)⟩

theorem rows_lower (n : ℕ) (r : Fin n → Profile × ℕ∞ × ℕ∞) (hi : Injective r)
    (he : ∀ i, ∃ y : sourceFields s Q, row y = r i) :
    (n : Cardinal) ≤ Cardinal.mk (CenteredComponents s Q) := by
  choose y hrow using he
  let g : sourceFields s Q → U := fun x => ⟨x.val,x.2.1⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have h : Injective (fun i => ConnectedComponents.mk (y i)) := by
    intro i j h
    apply hi
    rw [←hrow i,←hrow j]
    have ht := signature_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent
    have hm := congrArg hg.connectedComponentsMap h
    change hg.connectedComponentsMap (ConnectedComponents.mk (y i)) =
      hg.connectedComponentsMap (ConnectedComponents.mk (y j)) at hm
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk] at hm
    have he : Chambers.profile (y i).val = Chambers.profile (y j).val :=
      profile_eq (a:=g (y i)) (b:=g (y j)) hm
    have he' := congrArg Prod.snd ht
    exact Prod.ext he he'
  simpa only [Cardinal.mk_fin] using Cardinal.mk_le_of_injective h

end Chambers.Hopf

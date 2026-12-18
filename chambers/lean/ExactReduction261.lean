import Selected261

/-! A conditional exact reduction. Upper semicontinuity of the
number of closed orbits implies that the expansion is bijective and
that each of the marked normalized slices is open. -/
open Function Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Affine

variable {f : Coeff} {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop}
variable {b : Bool × Bool} {p : Plane}

theorem near_sigma (hf : f ∈ U) : ∀ᶠ g in 𝓝 f, sigma g = sigma f := by
  have he (g : Coeff) : sigma g = if 0 < delta g then -1 else 1 := by
    change (if (if 0 < delta g then 3 else 1) = (1:ℕ) then 1 else -1) = _
    by_cases h : 0 < delta g <;> simp [h]
  rcases lt_or_gt_of_ne (delta_ne_zero hf) with hn | hp
  · filter_upwards [continuous_delta.continuousAt.eventually_lt_const hn] with g hg
    simp [he,hn.not_gt,hg.not_gt]
  · filter_upwards [continuous_delta.continuousAt.eventually_const_lt hp] with g hg
    simp [he,hp,hg]

theorem centered_iff (f : Coeff) :
    Centered f ↔ f 0 = 0 ∧ f 6 = 0 ∧ f 1 + f 8 = 1 := by
  simp [Centered,vel,hom,tr,Prod.ext_iff,and_assoc]

theorem centered_convex : Convex ℝ {f : Coeff | Centered f} := by
  intro f hf g hg r t _ _ he
  obtain ⟨ha,hb,hc⟩ := (centered_iff _).1 hf
  obtain ⟨ha',hb',hc'⟩ := (centered_iff _).1 hg
  apply (centered_iff _).2
  simp [ha,hb,ha',hb']
  linear_combination he + r*hc + t*hc'

theorem local_join {A C : Set Coeff} (hc : Convex ℝ C) (hm : f ∈ C)
    (h : ∀ᶠ x in 𝓝 f, x ∈ C → x ∈ A) : ∀ᶠ x in 𝓝 f, x ∈ C → JoinedIn A f x := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.1 h
  let V := Metric.ball f r ∩ C
  have hf : f ∈ V := ⟨Metric.mem_ball_self hr,hm⟩
  have hp : IsPathConnected V := ((convex_ball _ _).inter hc).isPathConnected ⟨f,hf⟩
  have hsub : V ⊆ A := fun _ hx => hs hx.1 hx.2
  filter_upwards [Metric.ball_mem_nhds f hr] with x hx hy
  exact (hp.joinedIn f hf x ⟨hx,hy⟩).mono hsub

theorem UpperAt.near_source (ha : UpperAt f) (hf : f ∈ sourceFields s Q) :
    ∀ᶠ g in 𝓝 f, Centered g → g ∈ sourceFields s Q := by
  obtain ⟨hf,hs,hc,hw,ho,hQ⟩ := hf
  have hm := ha.mark hf hc.1
  have hz : Tendsto (fun g : Coeff => (g,(0:Plane))) (𝓝 f) (𝓝 (f,0)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have hf2 : ContinuousAt (fun g : Coeff => g 2) f := (continuous_apply 2).continuousAt
  have hp := hf2.eventually_const_lt hw.axes.1
  filter_upwards [open_U.mem_nhds hf,near_sigma hf,hz.eventually hm,hp] with g hg hsg he h2 hc'
  have hn : sizes g 0 = sizes f 0 := he hc'.1
  have hocc := occupied_iff.2 (show (sizes g 0).2 ≠ 0 by rw [hn]; exact occupied_iff.1 ho)
  have haxis : 0 < (jac g 0).2.1 := by simpa [jac] using h2
  exact ⟨hg,hsg.trans hs,hc',CW.of_focus (occupied_focus hocc).2 haxis,hocc,hn.symm ▸ hQ⟩

theorem UpperEverywhere.open_slice (H : UpperEverywhere) (s : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) :
    IsOpen (slice (sourceFields s Q) s) := by
  apply isOpen_iff_mem_nhds.2
  intro w hw
  have hm := (H _ hw.1).near_source hw
  filter_upwards [((family_cont s).tendsto w).eventually hm] with z hz
  exact hz (family_spec _ _).1

theorem UpperAt.empty (ha : UpperAt f) (he : f ∈ emptySubset) :
    ∀ᶠ g in 𝓝 f, g ∈ emptySubset := by
  filter_upwards [open_U.mem_nhds he.1,ha.stable he.1] with g hg ht
  exact ⟨hg,by simpa [he.2] using ht⟩

theorem UpperEverywhere.open_empty (H : UpperEverywhere) : IsOpen emptySubset :=
  isOpen_iff_mem_nhds.2 (fun f hf => (H f hf.1).empty hf)

theorem Suitable.value_cont (hm : Suitable b f p) :
    ContinuousAt (fun v : Coeff × Plane => value b v.1 v.2) (f,p) := by
  have h₁ : Continuous (fun v : Coeff × Plane => orient b v.1) := (orient_cont b).comp continuous_fst
  have h₂ : Continuous (fun v : Coeff × Plane => orientPt b v.2) :=
    (orientPt_cont b).comp continuous_snd
  have hc := (Zeros.tr_continuous.comp (h₁.prodMk h₂)).continuousAt (x := (f,p))
  exact (hc.inv₀ hm.time.ne').smul
    (change_contAt (continuousAt_const (y := Id2)) h₂.continuousAt.neg h₁.continuousAt id_pos.ne')

theorem Suitable.near (h : Suitable b f p) (hf : f ∈ U) :
    ∀ᶠ v : Coeff × Plane in 𝓝 (f,p), vel v.1 v.2 = 0 → Suitable b v.1 v.2 := by
  have hm : Continuous (fun v : Coeff × Plane => (orient b v.1,orientPt b v.2)) :=
    ((orient_cont b).comp continuous_fst).prodMk ((orientPt_cont b).comp continuous_snd)
  have ha : Continuous (fun v : Coeff × Plane => (jac v.1 v.2).2.1) := by unfold jac; fun_prop
  have ht := (Zeros.tr_continuous.comp hm).continuousAt (x := (f,p))
  have hz := (ha.comp hm).continuousAt (x := (f,p))
  filter_upwards [nest_lower hf p,ht.eventually_const_lt h.time,hz.eventually_const_lt h.axis]
    with v hv hv' haxis he
  have hc : 0 < ((field f).nest p).encard := pos_iff_ne_zero.2 (occupied_iff.1 h.occ)
  exact ⟨occupied_iff.2 (hc.trans_le (hv he)).ne',hv',haxis⟩

theorem Identifies.near {c : CenteredComponents s Q} (h : Identifies b f c)
    (H : UpperEverywhere) (hf : f ∈ U) : ∀ᶠ g in 𝓝 f, Identifies b g c := by
  obtain ⟨hs,p,hm,hQ,y,hy,rfl⟩ := h
  have hp := (occupied_focus hm.occ).1
  obtain ⟨a,ha⟩ := Zeros.branch_exists hp (simple_of_mem hf p hp)
  have hc : Tendsto (fun g => (g,a g)) (𝓝 f) (𝓝 (f,p)) := by
    simpa only [id_eq,ha.start] using (continuousAt_id.prodMk ha.continuous).tendsto
  have hv : Tendsto (fun g => value b g (a g)) (𝓝 f) (𝓝 y.val) := by
    rw [hy]
    have hh : Tendsto (fun v : Coeff × Plane => value b v.1 v.2)
        (𝓝 (f,p)) (𝓝 (value b f p)) := hm.value_cont
    simpa only [Function.comp_def] using hh.comp hc
  have hi := (H _ y.2.1).near_source y.2
  have hj := local_join centered_convex y.2.2.2.1 hi
  filter_upwards [open_U.mem_nhds hf,near_sigma hf,ha.solves,hc.eventually (hm.near hf),
    hc.eventually ((H _ hf).mark hf hp),hv.eventually hj] with g hg hsg he hm' hn hj
  have hm'' : Suitable b g (a g) := hm' he
  have hq : Q (sizes g (a g)) := (hn he).symm ▸ hQ
  have hx := hm''.value_mem hg (hsg.trans hs) hq
  have hx' := hj hx.2.2.1
  exact ⟨hsg.trans hs,a g,hm'',hq,⟨_,hx⟩,rfl,(mk_eq_of_joined hx'.joined_subtype).symm⟩

theorem Represents.near {c : Expansion} (h : Represents f c) (H : UpperEverywhere) (hf : f ∈ U) :
    ∀ᶠ g in 𝓝 f, Represents g c := by
  rcases c with c | (⟨a,c⟩ | ⟨a,c⟩)
  · obtain ⟨y,rfl,rfl⟩ := h
    have he := (H _ hf).empty y.2
    have hj := local_join (A := emptySubset) convex_univ (Set.mem_univ y.val)
      (he.mono (fun _ hg _ => hg))
    filter_upwards [hj] with g hg
    have hx := hg (Set.mem_univ _)
    exact ⟨⟨g,hx.target_mem⟩,rfl,(mk_eq_of_joined hx.joined_subtype).symm⟩
  · cases c <;> exact Identifies.near h H hf
  · cases c <;> exact Identifies.near h H hf

theorem UpperEverywhere.decode_constant (H : UpperEverywhere) : IsLocallyConstant decode := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  have h := (decode_spec x).near H x.2
  filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with y hy
  exact (decode_spec y).unique hy

theorem UpperEverywhere.expand_bijective (H : UpperEverywhere) : Bijective expand := by
  refine ⟨?_,expand_surjective⟩
  intro a b he
  obtain ⟨x,hx,hxa⟩ := decode_witness a
  obtain ⟨y,hy,hyb⟩ := decode_witness b
  have hm := H.decode_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.1 (hxa.trans (he.trans hyb.symm))) mem_connectedComponent
  exact hx.symm.trans (hm.trans hy)

theorem UpperEverywhere.count (H : UpperEverywhere) :
    B2 = countEmpty + 4*(countOne 1 + countOne (-1)) + 2*(countTwo 1 + countTwo (-1)) := by
  have h := Cardinal.mk_congr (Equiv.ofBijective expand H.expand_bijective).symm
  unfold Expansion BothSigns at h
  simp only [Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_bool] at h
  unfold B2 countEmpty countOne countTwo
  rw [show (4:Cardinal) = 2*2 by norm_num,add_assoc]
  exact h

/-- This is a reduction with six hypotheses. It is not a proof of
any of the five required component counts. -/
theorem exact_of_families (H : UpperEverywhere) (e : countEmpty = 39)
    (p₁ : countOne 1 = 13) (m₁ : countOne (-1) = 34)
    (p₂ : countTwo 1 = 9) (m₂ : countTwo (-1) = 8) : ExactCount := by
  rw [ExactCount,H.count,e,p₁,m₁,p₂,m₂]
  norm_num

end Chambers.Affine

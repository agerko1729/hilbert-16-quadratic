import WeakRows261

/-! Simultaneous cubic births at distinct weak marks. Both nests
are hyperbolic and no other closed orbit exists. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open Chambers.Affine
variable {f : Coeff} {p q : Plane} {d e R : ℝ}

structure Dual (f : Coeff) (p q : Plane) : Prop where
  distinct : p ≠ q
  simple : SimpleZeros f
  infinite : ¬badInfinity f
  nocircuit : ¬circuit f
  no_orbit : ∀ z T, ¬ ClosedOrbit f z T
  only : ∀ r, vel f r = 0 → 0 < det f r → tr f r = 0 → r = p ∨ r = q

theorem Dual.near_finite (h : Dual f p q) : ∀ᶠ g in 𝓝 f,
    vel g p = 0 → vel g q = 0 → tr g p ≠ 0 → tr g q ≠ 0 → ¬badFinite g := by
  have hl := leading_of_good_infinity h.infinite
  have hfin := Zeros.finite hl h.simple
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl h.simple
  have hk (r) (hr : r ∈ zeros f) : ∀ᶠ g in 𝓝 f, vel g p = 0 → vel g q = 0 →
      det g (b r g) ≠ 0 ∧ (0 < det g (b r g) → tr g (b r g) = 0 → b r g = p ∨ b r g = q) := by
    have hh := hb r hr
    have ht : Tendsto (fun g => (g,b r g)) (𝓝 f) (𝓝 (f,r)) := by
      simpa only [id_eq,hh.start] using (continuousAt_id.prodMk hh.continuous).tendsto
    have ha := Zeros.det_continuous.continuousAt (x:=(f,r))
    have htr := Zeros.tr_continuous.continuousAt (x:=(f,r))
    rcases lt_or_gt_of_ne (h.simple r hr) with hd|hd
    · filter_upwards [ht.eventually (ha.eventually_lt_const hd)] with g hg _ _
      exact ⟨hg.ne,fun h => (hg.not_ge h.le).elim⟩
    by_cases he : tr f r = 0
    · have heq := h.only r hr hd he
      have hu : ∀ᶠ g in 𝓝 f, vel g r = 0 → b r g = r :=
        (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hh.unique
      filter_upwards [ht.eventually (ha.eventually_const_lt hd),hu] with g hg he hp hq
      refine ⟨hg.ne',fun _ _ => ?_⟩
      rcases heq with rfl|rfl
      · exact .inl (he hp)
      · exact .inr (he hq)
    filter_upwards [ht.eventually (ha.eventually_const_lt hd),ht.eventually (htr.eventually_ne he)]
      with g hg hg' _ _
    exact ⟨hg.ne',fun _ h => (hg' h).elim⟩
  filter_upwards [hbij,hfin.eventually_all.mpr hk] with g hb hh hp hq ht hu
  rintro ⟨x,hx,hbad⟩
  obtain ⟨r,hr,rfl⟩ := hb.2.2 hx
  obtain ⟨ha,he⟩ := hh _ hr hp hq
  rcases hbad with hbad | ⟨hd,hzero⟩
  · exact ha hbad
  change tr g (b r g) = 0 at hzero
  rcases he hd hzero with eq|eq
  · exact ht (eq ▸ hzero)
  · exact hu (eq ▸ hzero)

theorem Dual.capture (h : Dual f p q) (hr : 0 < R) :
    ∀ᶠ g in 𝓝 f, ∀ G, (field g).PeriodicOrbit G → G ∈ small g p R ∪ small g q R := by
  let W := fun z => affine ⁻¹' Metric.ball (affine z) R
  have hw : ∀ z, Limit.weak f z → W z ∈ 𝓝 z := by
    rintro z ⟨_,ht,_,_⟩
    have hn := ht.ne'
    have hc : ContinuousAt affine z := by unfold affine; fun_prop
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  have hs := Limit.simple_capture h.simple h.infinite h.nocircuit (S:=∅)
    (fun z T he => (h.no_orbit z T he).elim) (W:=W) hw
  filter_upwards [hs] with g hg G hG
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  rcases hg z T hz with ⟨t,ht⟩|⟨w,⟨hw,ht,hd,htr⟩,hm⟩
  · exact ht.elim
  have hv : G ∈ small g (affine w) R := by
    refine ⟨hG,fun x hx => ?_⟩
    have h' := hm (he.symm.subset (mem_image_of_mem Lift.up hx))
    change affine (Lift.up x) ∈ Metric.ball (affine w) R at h'
    rwa [Lift.affine_up] at h'
  rcases h.only _ (finite_zero ht.ne' hw.2).2 hd htr with eq|eq
  · exact .inl (eq ▸ hv)
  · exact .inr (eq ▸ hv)

theorem Dual.near (h : Dual f p q) (hp : Local f p d) (hq : Local f q e) :
    ∀ᶠ g in 𝓝 f, vel g p = 0 → vel g q = 0 → tr g p*d < 0 → tr g q*e < 0 →
      g ∈ U ∧ sizes g p = (2,1) ∧ sizes g q = (2,1) := by
  obtain ⟨r,hr,hp'⟩ := hp
  obtain ⟨s,hs,hq'⟩ := hq
  have h₁ := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hp' r hr)
  have h₂ := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hq' s hs)
  filter_upwards [h.capture (lt_min hr hs),h.near_finite,good_infinity_persists h.infinite,
    Limit.simple_no_circuit h.simple h.infinite h.nocircuit,h₁,h₂]
    with g hcap hf hi hc hp hq hz hv ht hu
  obtain ⟨G,hG,_,he⟩ := (hp hz).2 ht
  obtain ⟨H,hH,_,he'⟩ := (hq hv).2 hu
  change small g p r = {G} at he
  change small g q s = {H} at he'
  have hdis := (FourCycles.disk_marks (field g)).disjoint h.distinct
  have hn : G ≠ H := by
    rintro rfl
    exact Set.disjoint_left.mp hdis hG.1 hH.1
  have hall (T) (hT : (field g).PeriodicOrbit T) : T = G ∨ T = H := by
    rcases hcap T hT with h|h
    · exact .inl (he.subset (small_mono _ _ (min_le_left _ _) h))
    · exact .inr (he'.subset (small_mono _ _ (min_le_right _ _) h))
  have hm : g ∈ U := by
    apply (regular_iff _).mpr
    rintro (h|h|h|h)
    · exact hf hz hv (left_ne_zero_of_mul ht.ne) (left_ne_zero_of_mul hu.ne) h
    · exact hi h
    · exact Capture.nonneutral_of_hyperbolic (fun T hT =>
        (hall T hT).elim (fun he => he.symm ▸ hG.2) (fun he => he.symm ▸ hH.2)) h
    · exact hc h
  have heq : (field g).cycles = {G,H} := Set.Subset.antisymm (fun _ h => hall _ h.1)
    (insert_subset hG.1.1 (singleton_subset_iff.mpr hH.1.1))
  have he₁ : (field g).nest p = {G} := by
    refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hG.1)
    intro T hT
    rcases hall T hT.1.1 with eq|rfl
    · exact eq
    exact (Set.disjoint_left.mp hdis hT hH.1).elim
  have he₂ : (field g).nest q = {H} := by
    refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hH.1)
    intro T hT
    rcases hall T hT.1.1 with rfl|eq
    · exact (Set.disjoint_left.mp hdis hG.1 hT).elim
    exact eq
  exact ⟨hm,by simp [sizes,heq,he₁,encard_pair hn],by simp [sizes,heq,he₂,encard_pair hn]⟩

end Chambers.Hopf

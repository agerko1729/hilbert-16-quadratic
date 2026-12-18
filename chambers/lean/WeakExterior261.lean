import Split261

/-! Uniform capture at a single weak mark with an arbitrary finite
collection of exterior hyperbolic periodic images. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open Chambers.Affine

structure SimpleMark (f : Coeff) (p : Plane) : Prop where
  zero : vel f p = 0
  positive : 0 < det f p
  trace : tr f p = 0
  simple : SimpleZeros f
  infinite : ¬badInfinity f
  nocircuit : ¬circuit f
  hyperbolic : ¬neutral f
  only : ∀ q, vel f q = 0 → 0 < det f q → tr f q = 0 → q = p

variable {f g : Coeff} {p : Plane} {R d : ℝ}

theorem SimpleMark.near_finite (h : SimpleMark f p) : ∀ᶠ w : Coeff × Plane in 𝓝 (f,p),
    vel w.1 w.2 = 0 → tr w.1 w.2 ≠ 0 → ¬badFinite w.1 := by
  have hl := leading_of_good_infinity h.infinite
  have hfin := Zeros.finite hl h.simple
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl h.simple
  have hk (q) (hq : q ∈ hfin.toFinset) : ∀ᶠ g in 𝓝 f,
      det g (b q g) ≠ 0 ∧ (0 < det g (b q g) → tr g (b q g) = 0 → q = p) := by
    have hz := hfin.mem_toFinset.mp hq
    have hh := hb q hz
    have ht : Tendsto (fun g => (g,b q g)) (𝓝 f) (𝓝 (f,q)) := by
      simpa only [id_eq,hh.start] using (continuousAt_id.prodMk hh.continuous).tendsto
    have ha := Zeros.det_continuous.continuousAt (x:=(f,q))
    have htr := Zeros.tr_continuous.continuousAt (x:=(f,q))
    rcases lt_or_gt_of_ne (h.simple q hz) with hd|hd
    · filter_upwards [ht.eventually (ha.eventually_lt_const hd)] with g hg
      exact ⟨hg.ne,fun h => (hg.not_ge h.le).elim⟩
    by_cases he : tr f q = 0
    · filter_upwards [ht.eventually (ha.eventually_const_lt hd)] with g hg
      exact ⟨hg.ne',fun _ _ => h.only _ hz hd he⟩
    filter_upwards [ht.eventually (ha.eventually_const_lt hd),ht.eventually (htr.eventually_ne he)]
      with g hg hg'
    exact ⟨hg.ne',fun _ h => (hg' h).elim⟩
  have hf := hbij.and ((Finset.eventually_all _).mpr hk)
  filter_upwards [(continuous_fst.tendsto (f,p)).eventually hf,(hb p h.zero).unique]
    with w hw he hp htrace
  rintro ⟨q,hq,hbad⟩
  obtain ⟨r,hr,rfl⟩ := hw.1.2.2 hq
  have hk := hw.2 _ (hfin.mem_toFinset.mpr hr)
  rcases hbad with hbad | ⟨hd,ht⟩
  · exact hk.1 hbad
  change tr w.1 (b r w.1) = 0 at ht
  rw [hk.2 hd ht,he hp] at ht
  exact htrace ht

theorem SimpleMark.capture (h : SimpleMark f p) (hr : 0 < R) :
    ∀ᶠ w : Mark in 𝓝 (f,p), ∃ j : (field f).cycles → FourCycles.Orbit,
      (∀ i, (field w.1).hyperbolic (j i)) ∧
      (∀ G, (field w.1).PeriodicOrbit G → G ∈ small w.1 w.2 R ∨ G ∈ range j) := by
  classical
  let C := (field f).cycles
  have : Finite C := (cycles_finite f).to_subtype
  choose W hW hsub he using Capture.tube h.hyperbolic
  let W' := ⋃ i : C, W i
  let S := affine ⁻¹' W'
  have hS : ∀ z T, ClosedOrbit f z T → ∃ t, S ∈ 𝓝 (z t) := by
    intro z T hz
    let i : C := ⟨range (affine ∘ z),Return.orbit_isolated h.hyperbolic hz.projects⟩
    have hv : affine (z 0) ∈ W' := mem_iUnion_of_mem i (hsub i (mem_range_self 0))
    have ht := (hz.interior 0).ne'
    have hc : ContinuousAt affine (z 0) := by unfold affine; fun_prop
    exact ⟨0,hc.preimage_mem_nhds ((isOpen_iUnion hW).mem_nhds hv)⟩
  let V := affine ⁻¹' Metric.ball p (R/2)
  have hw : ∀ z, Limit.weak f z → V ∈ 𝓝 z := by
    rintro z ⟨hz,ht,hd,he⟩
    have hn := ht.ne'
    have eqn := h.only _ (finite_zero ht.ne' hz.2).2 hd he
    have hc : ContinuousAt affine z := by unfold affine; fun_prop
    exact hc.preimage_mem_nhds (by rw [eqn]; exact Metric.ball_mem_nhds _ (half_pos hr))
  have hs := Limit.simple_capture h.simple h.infinite h.nocircuit hS (W:=fun _ => V) hw
  filter_upwards [(continuous_fst.tendsto (f,p)).eventually (hs.and (eventually_all.mpr he)),
    (continuous_snd.tendsto (f,p)).eventually (Metric.ball_mem_nhds p (half_pos hr))] with w hw hf
  choose j hj hk using hw.2
  refine ⟨fun i => (j i).val,hj,fun G hG => ?_⟩
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  rcases hw.1 z T hz with ⟨t,ht⟩|⟨_,_,hh⟩
  · obtain ⟨u,hu,hu'⟩ := he.subset (mem_range_self t)
    change affine (z t) ∈ ⋃ i, W i at ht
    rw [←hu',Lift.affine_up] at ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact .inr ⟨i,(hk i G hG ⟨u,hu,hi⟩).symm⟩
  left
  refine ⟨hG,fun x hx => ?_⟩
  have hv := hh (he.symm.subset (mem_image_of_mem Lift.up hx))
  change dist (affine (Lift.up x)) p < R/2 at hv
  rw [Lift.affine_up] at hv
  change dist w.2 p < R/2 at hf
  rw [dist_comm] at hf
  exact (dist_triangle x p w.2).trans_lt (by linarith)

theorem SimpleMark.upper (h : SimpleMark f p) (hr : 0 < R) :
    ∀ᶠ w in 𝓝 (f,p),
      (field w.1).cycles.encard ≤ (field f).cycles.encard+(small w.1 w.2 R).encard ∧
      (vel w.1 w.2=0 → tr w.1 w.2≠0 →
        (∀ G ∈ small w.1 w.2 R, (field w.1).hyperbolic G) → w.1 ∈ U) := by
  have hh := (good_infinity_persists h.infinite).and
    (Limit.simple_no_circuit h.simple h.infinite h.nocircuit)
  filter_upwards [h.capture hr,h.near_finite,(continuous_fst.tendsto (f,p)).eventually hh]
    with w hw hf hg
  obtain ⟨j,hj,hk⟩ := hw
  constructor
  · have hsub : (field w.1).cycles ⊆ range j ∪ small w.1 w.2 R :=
      fun G h => (hk G h.1).symm
    have hle : (range j).encard ≤ (field f).cycles.encard := by
      rw [←image_univ]
      simpa using encard_image_le j univ
    exact (encard_mono hsub).trans ((encard_union_le _ _).trans (add_le_add_left hle _))
  intro hz htr hsmall
  apply (regular_iff _).mpr
  have hn : ¬neutral w.1 := Capture.nonneutral_of_hyperbolic (by
    intro G hG
    rcases hk _ hG with hG | ⟨i,rfl⟩
    · exact hsmall _ hG
    exact hj i)
  rintro (h|h|h|h)
  · exact hf hz htr h
  · exact hg.1 h
  · exact hn h
  · exact hg.2 h

end Chambers.Hopf

import Split261
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open Chambers.Affine

structure WithOuter (f : Coeff) (p : Plane) : Prop where
  zero : vel f p = 0
  positive : 0 < det f p
  trace : tr f p = 0
  simple : SimpleZeros f
  infinite : ¬badInfinity f
  nocircuit : ¬circuit f
  low : p.2<0
  old : ∃ G, (field f).PeriodicOrbit G ∧ (field f).hyperbolic G ∧ G ⊆ {x | 0<x.2} ∧
    ∀ H, (field f).PeriodicOrbit H → H=G
  only : ∀ q, vel f q = 0 → 0 < det f q → tr f q = 0 → q = p

variable {f g : Coeff} {p : Plane} {R d : ℝ}

theorem WithOuter.near_finite (h : WithOuter f p) : ∀ᶠ w : Coeff × Plane in 𝓝 (f,p),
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

theorem WithOuter.capture (h : WithOuter f p) (hr : 0 < R) :
    ∀ᶠ w : Coeff × Plane in 𝓝 (f,p), ∃ J, J ∈ (field w.1).cycles ∧ (field w.1).hyperbolic J ∧
      J ⊆ {x | 0<x.2} ∧ ∀ G, (field w.1).PeriodicOrbit G → G=J ∨ G ∈ small w.1 w.2 R := by
  obtain ⟨H,hH,hh,hpos,huni⟩ := h.old
  obtain ⟨W,hW,hi,hh'⟩ := Capture.uniform hh hH (isOpen_lt continuous_const continuous_snd) hpos
  have hS (z) (T) (hz : ClosedOrbit f z T) : ∃ t, affine ⁻¹' W ∈ 𝓝 (z t) := by
    have he := huni _ hz.projects
    have hm := hi (he.subset (mem_range_self 0))
    have ht := (hz.interior 0).ne'
    have hc : ContinuousAt affine (z 0) := by unfold affine; fun_prop
    exact ⟨0,hc.preimage_mem_nhds (hW.mem_nhds hm)⟩
  let V := affine ⁻¹' Metric.ball p (R/2)
  have hw : ∀ z, Limit.weak f z → V ∈ 𝓝 z := by
    rintro z ⟨hz,ht,hd,he⟩
    have hn := ht.ne'
    have eqn := h.only _ (finite_zero ht.ne' hz.2).2 hd he
    have hc : ContinuousAt affine z := by unfold affine; fun_prop
    exact hc.preimage_mem_nhds (by rw [eqn]; exact Metric.ball_mem_nhds _ (half_pos hr))
  have hs := Limit.simple_capture h.simple h.infinite h.nocircuit hS (W:=fun _ => V) hw
  filter_upwards [(continuous_fst.tendsto (f,p)).eventually hs,
    (continuous_snd.tendsto (f,p)).eventually (Metric.ball_mem_nhds p (half_pos hr)),
    (continuous_fst.tendsto (f,p)).eventually ((Affine.physical_params.tendsto f).eventually hh')]
    with w hw hf hout
  rw [FourCycles.Flow.field_coefficients] at hout
  obtain ⟨J,hJ,hΓ,hup,hu⟩ := hout
  refine ⟨J,hJ,hΓ,hup,fun G hG => ?_⟩
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  rcases hw z T hz with ⟨t,ht⟩|⟨_,_,hh⟩
  · obtain ⟨x,hx,hee⟩ := he.subset (mem_range_self t)
    change affine (z t) ∈ W at ht
    rw [← hee,Lift.affine_up] at ht
    exact .inl (hu G hG ⟨x,hx,ht⟩)
  right
  refine ⟨hG,fun x hx => ?_⟩
  have hv := hh (he.symm.subset (mem_image_of_mem Lift.up hx))
  change dist (affine (Lift.up x)) p < R/2 at hv
  rw [Lift.affine_up] at hv
  change dist w.2 p < R/2 at hf
  rw [dist_comm] at hf
  exact (dist_triangle x p w.2).trans_lt (by linarith)

end Chambers.Hopf

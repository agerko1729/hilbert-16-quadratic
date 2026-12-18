import Hopf261
import SimpleLimit261
import SourceLower261

/-! Globalizing the local weak-focus alternative when the limiting
field has no periodic orbit, no circuit, and a single weak mark. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open Chambers.Affine

structure Clean (f : Coeff) (p : Plane) : Prop where
  zero : vel f p = 0
  positive : 0 < det f p
  trace : tr f p = 0
  simple : SimpleZeros f
  infinite : ¬badInfinity f
  nocircuit : ¬circuit f
  no_orbit : ∀ z T, ¬ ClosedOrbit f z T
  only : ∀ q, vel f q = 0 → 0 < det f q → tr f q = 0 → q = p

variable {f g : Coeff} {p : Plane} {R d : ℝ}

theorem Clean.near_finite (h : Clean f p) : ∀ᶠ w : Coeff × Plane in 𝓝 (f,p),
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

theorem Clean.capture (h : Clean f p) (hr : 0 < R) :
    ∀ᶠ w : Coeff × Plane in 𝓝 (f,p), ∀ G, (field w.1).PeriodicOrbit G → G ∈ small w.1 w.2 R := by
  let V := affine ⁻¹' Metric.ball p (R/2)
  have hw : ∀ z, Limit.weak f z → V ∈ 𝓝 z := by
    rintro z ⟨hz,ht,hd,he⟩
    have hn := ht.ne'
    have eqn := h.only _ (finite_zero ht.ne' hz.2).2 hd he
    have hc : ContinuousAt affine z := by unfold affine; fun_prop
    exact hc.preimage_mem_nhds (by rw [eqn]; exact Metric.ball_mem_nhds _ (half_pos hr))
  have hs := Limit.simple_capture h.simple h.infinite h.nocircuit (S:=∅)
    (fun z T he => (h.no_orbit z T he).elim) (W:=fun _ => V) hw
  filter_upwards [(continuous_fst.tendsto (f,p)).eventually hs,
    (continuous_snd.tendsto (f,p)).eventually (Metric.ball_mem_nhds p (half_pos hr))]
    with w hw hf G hG
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic hG
  rcases hw z T hz with ⟨t,ht⟩|⟨_,_,hh⟩
  · exact ht.elim
  refine ⟨hG,fun x hx => ?_⟩
  have hv := hh (he.symm.subset (mem_image_of_mem Lift.up hx))
  change dist (affine (Lift.up x)) p < R/2 at hv
  rw [Lift.affine_up] at hv
  change dist w.2 p < R/2 at hf
  rw [dist_comm] at hf
  exact (dist_triangle x p w.2).trans_lt (by linarith)

theorem Clean.near (h : Clean f p) (hlocal : Local f p d) :
    ∀ᶠ w : Coeff × Plane in 𝓝 (f,p), vel w.1 w.2 = 0 →
      (0 < tr w.1 w.2*d → w.1 ∈ emptySubset) ∧
      (tr w.1 w.2*d < 0 → w.1 ∈ U ∧ sizes w.1 w.2 = (1,1)) := by
  obtain ⟨R,hR,hl⟩ := hlocal
  have hboth := (good_infinity_persists h.infinite).and (Limit.simple_no_circuit h.simple h.infinite h.nocircuit)
  filter_upwards [h.capture hR,h.near_finite,(continuous_fst.tendsto (f,p)).eventually hboth,hl _ hR]
    with w hc hf hh hd he
  have hreg (ht : tr w.1 w.2 ≠ 0)
      (hcy : ∀ G, (field w.1).PeriodicOrbit G → (field w.1).hyperbolic G) : w.1 ∈ U := by
    apply (regular_iff _).mpr
    rintro (hn|hn|hn|hn)
    · exact hf he ht hn
    · exact hh.1 hn
    · exact Capture.nonneutral_of_hyperbolic hcy hn
    · exact hh.2 hn
  constructor
  · intro hp
    have ht := (hd he).1 hp
    have hx (G) (hG : (field w.1).PeriodicOrbit G) : False := by
      have hv := hc _ hG
      rw [ht] at hv
      exact hv
    exact ⟨hreg (left_ne_zero_of_mul hp.ne') (fun _ he => (hx _ he).elim),
      Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hx _ h.1)⟩
  intro hp
  obtain ⟨G,hG,_,ht⟩ := (hd he).2 hp
  have hx (C) (hC : (field w.1).PeriodicOrbit C) : C = G :=
    mem_singleton_iff.mp (ht.subset (hc _ hC))
  have hs : (field w.1).cycles = {G} :=
    Set.Subset.antisymm (fun _ h => hx _ h.1) (singleton_subset_iff.mpr hG.1.1)
  have hn : (field w.1).nest w.2 = {G} :=
    Set.Subset.antisymm (fun _ h => hx _ h.1.1) (singleton_subset_iff.mpr hG.1)
  exact ⟨hreg (left_ne_zero_of_mul hp.ne) (fun _ h => (hx _ h).symm ▸ hG.2),
    by simp [sizes,hs,hn]⟩


/-- Add a multiple of (x-p.x,0), leaving the marked zero fixed. -/
def detune (f : Coeff) (p : Plane) (t : ℝ) : Coeff :=
  ![f 0 - t*p.1,f 1+t,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11]

theorem detune_start (f : Coeff) (p : Plane) : detune f p 0 = f := by
  ext i; fin_cases i <;> simp [detune]

theorem detune_cont (f : Coeff) (p : Plane) : Continuous (detune f p) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [detune] <;> fun_prop

theorem detune_limit (f : Coeff) (p : Plane) :
    Tendsto (fun t => (detune f p t,p)) (𝓝[>] 0) (𝓝 (f,p)) := by
  have hc := ((detune_cont f p).tendsto 0).prodMk_nhds (tendsto_const_nhds (x:=p))
  rw [detune_start] at hc
  exact hc.mono_left nhdsWithin_le_nhds

theorem detune_zero (f : Coeff) (p : Plane) (t : ℝ) : vel (detune f p t) p = vel f p := by
  simp [vel,hom,detune]
  ring

theorem detune_tr (f : Coeff) (p : Plane) (t : ℝ) : tr (detune f p t) p = tr f p + t := by
  simp [tr,detune]
  ring

theorem detune_axis (f : Coeff) (p : Plane) (t : ℝ) :
    (jac (detune f p t) p).2.1 = (jac f p).2.1 := rfl

theorem detune_tags (f : Coeff) (p : Plane) (t : ℝ) :
    sigma (detune f p t) = sigma f ∧ leadingTag (detune f p t) = leadingTag f := ⟨rfl,rfl⟩

theorem Clean.source_side (h : Clean f p) (hlocal : Local f p d) (hd : d < 0)
    (ha : 0 < (jac f p).2.1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let g := detune f p t
      g ∈ U ∧ 0 < tr g p ∧ CW g p ∧ sizes g p = (1,1) := by
  filter_upwards [(detune_limit f p).eventually (h.near hlocal),self_mem_nhdsWithin]
    with t ht hpos
  let g := detune f p t
  have htr : 0 < tr g p := by rw [detune_tr,h.trace,zero_add]; exact hpos
  obtain ⟨hg,hs⟩ := (ht ((detune_zero _ _ _).trans h.zero)).2 (mul_neg_of_pos_of_neg htr hd)
  change sizes g p = (1,1) at hs
  have hp := occupied_iff.2 (show (sizes g p).2 ≠ 0 by rw [hs]; norm_num)
  exact ⟨hg,htr,CW.of_focus (occupied_focus hp).2 ha,hs⟩

end Chambers.Hopf

import WeakGlobal261

/-! Near a simple field whose only events are ordinary
Hopf points, avoiding the trace walls suffices. All
equilibria may move, and old hyperbolic cycles are allowed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.TraceWall
open Chambers.Affine
variable {f : Coeff} {p : Plane}

def Fair (f : Coeff) := ∀ᶠ g in 𝓝 f, ¬badFinite g → g ∈ U
def weak (f : Coeff) := {p | vel f p=0 ∧ 0<det f p ∧ tr f p=0}

theorem fair_of_mem (h : f ∈ U) : Fair f := by
  filter_upwards [open_U.mem_nhds h] with _ hu _
  exact hu

theorem ball {b : Coeff → Plane} (h : p ∈ weak f) (hn : Hopf.first f p ≠ 0)
    (hb : Zeros.Branch f p b) :
    ∃ V ∈ 𝓝 p, ∀ᶠ g in 𝓝 f, ¬badFinite g →
      ∀ G, (field g).PeriodicOrbit G → G ⊆ V → (field g).hyperbolic G := by
  obtain ⟨R,hR,hl⟩ := Hopf.cubic h.1 h.2.2 h.2.1 hn
  let V := Metric.ball p (R/2)
  have hV : V ∈ 𝓝 p := Metric.ball_mem_nhds _ (half_pos hR)
  have hd : Tendsto (fun g => (g,b g)) (𝓝 f) (𝓝 (f,p)) := by
    simpa only [id_eq,hb.start] using (continuousAt_id.prodMk hb.continuous).tendsto
  refine ⟨V,hV,?_⟩
  filter_upwards [hd.eventually (hl R hR),hb.solves,(continuous_snd.tendsto (f,p) |>.comp hd).eventually hV,
    hd.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt h.2.1)] with g he hg hz hp hgood G hG hsub
  have hr : G ∈ Hopf.small g (b g) R := by
    refine ⟨hG,fun x hx => ?_⟩
    have hs : dist x p<R/2 := hsub hx
    have ht : dist (b g) p<R/2 := hz
    rw [dist_comm] at ht
    exact (dist_triangle x p (b g)).trans_lt (by linarith)
  have ht : tr g (b g) ≠ 0 := fun hh => hgood ⟨_,hg,.inr ⟨hp,hh⟩⟩
  rcases lt_or_gt_of_ne (mul_ne_zero ht hn) with hv|hv
  · obtain ⟨K,hK,_,hs⟩ := (he hg).2 hv
    exact (mem_singleton_iff.mp (hs.subset hr)).symm ▸ hK.2
  rw [(he hg).1 hv] at hr
  exact hr.elim

theorem fair (hs : SimpleZeros f) (hi : ¬badInfinity f) (hn : ¬neutral f) (hc : ¬circuit f)
    (hfirst : ∀ p ∈ weak f, Hopf.first f p ≠ 0) : Fair f := by
  classical
  let C := (field f).cycles
  have : Finite C := (cycles_finite f).to_subtype
  choose W hW hsub he using Capture.tube hn
  let S := affine ⁻¹' (⋃ i : C, W i)
  have hS : ∀ z T, ClosedOrbit f z T → ∃ t, S ∈ 𝓝 (z t) := by
    intro z T hz
    let i : C := ⟨range (affine ∘ z),Return.orbit_isolated hn hz.projects⟩
    have hv : affine (z 0) ∈ ⋃ i : C, W i := mem_iUnion_of_mem i (hsub i (mem_range_self 0))
    have ht := (hz.interior 0).ne'
    have hh : ContinuousAt affine (z 0) := by unfold affine;fun_prop
    exact ⟨0,hh.preimage_mem_nhds ((isOpen_iUnion hW).mem_nhds hv)⟩
  have hl := leading_of_good_infinity hi
  have hfin : (weak f).Finite := (Zeros.finite hl hs).subset (fun _ h => h.1)
  obtain ⟨b,hb,_⟩ := Zeros.exists_bijections hl hs
  have hnear (p : Plane) : ∃ V ∈ 𝓝 p, p ∈ weak f → ∀ᶠ g in 𝓝 f, ¬badFinite g →
      ∀ G, (field g).PeriodicOrbit G → G ⊆ V → (field g).hyperbolic G := by
    by_cases hp : p ∈ weak f
    · obtain ⟨V,hV,h⟩ := ball hp (hfirst p hp) (hb _ hp.1)
      exact ⟨V,hV,fun _ => h⟩
    exact ⟨univ,univ_mem,fun h => (hp h).elim⟩
  choose V hV hball using hnear
  let O := fun x : Space => affine ⁻¹' V (affine x)
  have ho : ∀ x, Limit.weak f x → O x ∈ 𝓝 x := by
    rintro x ⟨_,hw,_⟩
    have hh := hw.ne'
    have ht : ContinuousAt affine x := by unfold affine;fun_prop
    exact ht.preimage_mem_nhds (hV _)
  have hag := Limit.simple_capture hs hi hc hS ho
  have hb' := (Finset.eventually_all hfin.toFinset).mpr (fun p hp => hball p (hfin.mem_toFinset.mp hp))
  filter_upwards [hag,hb',eventually_all.mpr he,good_infinity_persists hi,
    Limit.simple_no_circuit hs hi hc] with g hg hv hw hi' hc' hf
  have hn' : ¬neutral g := by
    apply Capture.nonneutral_of_hyperbolic
    intro G hG
    obtain ⟨z,T,hz,hzr⟩ := Lift.of_periodic hG
    rcases hg _ _ hz with ⟨t,ht⟩|⟨u,⟨hu,hr,hh,he⟩,hinc⟩
    · obtain ⟨p,hp,he⟩ := hzr.subset (mem_range_self t)
      change affine (z t) ∈ ⋃ i : C, W i at ht
      rw [←he,Lift.affine_up] at ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      obtain ⟨j,hj,hk⟩ := hw i
      rwa [hk G hG ⟨p,hp,hi⟩]
    have hp : affine u ∈ weak f := ⟨(finite_zero hr.ne' hu.2).2,hh,he⟩
    apply hv _ (hfin.mem_toFinset.mpr hp) hf _ hG
    intro p hpp
    have hinc' := hinc (hzr.symm.subset (mem_image_of_mem Lift.up hpp))
    change affine (Lift.up p) ∈ V (affine u) at hinc'
    rwa [Lift.affine_up] at hinc'
  exact (regular_iff g).mpr fun he => he.elim hf (fun h => h.elim hi' (fun h => h.elim hn' hc'))
end Chambers.TraceWall

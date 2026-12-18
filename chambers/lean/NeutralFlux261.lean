/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.SectionTour

/-! The smooth tour argument of FourCycles.SectionTour applies
to every periodic orbit when the divergence is nonzero somewhere.
This version does not assume that the orbit is isolated. -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Retention.Section
variable {F : Field} {Γ : Orbit} (h : Section F Γ)

theorem active_trace (hc : F.PeriodicOrbit Γ) (hn : ∃ q, F.trace q ≠ 0) :
    ∃ t ∈ Icc 0 h.T, F.trace (h.z t) ≠ 0 := by
  by_contra! he
  obtain ⟨q,hq⟩ := hn
  refine hq (divergence_all hc ?_ q)
  intro z hz
  obtain ⟨t,ht,rfl⟩ := h.image.symm.subset hz
  exact he _ ht

private lemma input_zero (a : Affine) : input (perturb F a) (0,0) = origin F := by
  simp [input,origin]

private def sectArc (a : Affine) (q : ℝ × Plane) :=
  h.arc (input (perturb F a) q.2) q.1

private theorem arc_agrees (a : Affine) {t : ℝ} (ht : t ∈ Icc 0 h.T) :
    h.sectArc a (t,0,0) = h.z t := by
  simp only [sectArc,input_zero,h.arc_origin ht]

/-- Construct the trajectory family in the variational formula from the
quadratic field itself. -/
theorem trace_tour (hc : F.PeriodicOrbit Γ) (hn : ∃ q, F.trace q ≠ 0) {K : Set Plane} (hK : Γ ⊆ K) (a : Affine) :
    ∃ q : SmoothTour F a K (h.family (perturb F a)) 0, 0 < q.normal := by
  let f := input (perturb F a)
  have he : f (0,0) = origin F := input_zero a
  have hf : ContDiff ℝ ⊤ f := smooth_input (perturb_smooth F a)
  have hlim : Tendsto f (𝓝 (0,0)) (𝓝 (origin F)) := he ▸ hf.continuous.continuousAt.tendsto
  have ht := h.analytic_time
  rw [←he] at ht
  have hu : ∀ t ∈ Icc 0 h.T, t ∈ Ioo (-h.flow.δ) (h.T+h.flow.δ) := by
    intro t ht; exact ⟨by linarith [ht.1,h.flow.pos],by linarith [ht.2,h.flow.pos]⟩
  let q : SmoothTour F a K (h.family (perturb F a)) 0 := {
    T := h.T
    period_pos := h.pos
    z := h.sectArc a
    sectionMap := h.B.point
    time := h.time ∘ f
    base := by simp [he,h.time_origin]
    dsec := (h.B.pointD 0).differentiableAt
    dtime := (ht.comp hf.contDiffAt.analyticAt).differentiableAt
    ddisp := (h.analytic_family (perturb_zero F a) (perturb_smooth F a)).differentiableAt
    start := (hlim.eventually h.near_regular).mono fun p hr => hr.1
    returns := by
      filter_upwards [hlim.eventually h.near_first] with p hp
      change h.arc (f p) (h.time (f p)) = h.B.point (p.1 + (h.ret (f p) - p.1))
      rw [add_sub_cancel]
      exact hp.2.1.symm
    bounds := by
      intro t ht
      rw [h.arc_agrees a ht]
      exact hK (h.image.subset ⟨t,ht,rfl⟩)
    smooth := by
      intro t ht
      have hs := (h.near_regular.self_of_nhds.2 _ (hu t ht)).1
      rw [←he] at hs
      have hv : ContDiff ℝ ⊤ (fun q : ℝ × Plane => (f q.2,q.1)) :=
        (hf.comp contDiff_snd).prodMk contDiff_fst
      have hs' := (hs.contDiffAt (n := 2)).comp (t, (0:ℝ), (0:ℝ)) (hv.of_le le_top).contDiffAt
      exact hs'
    ode := by
      intro t ht
      have hl : Tendsto (fun q : ℝ × Plane => f q.2) (𝓝 (t,0,0)) (𝓝 (origin F)) :=
        hlim.comp continuousAt_snd.tendsto
      have hr : ∀ᶠ q : ℝ × Plane in 𝓝 (t,0,0), q.1 ∈ Ioo (-h.flow.δ) (h.T+h.flow.δ) :=
        continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds (hu _ ht))
      filter_upwards [hl.eventually h.near_regular,hr] with p hp hv
      exact (hp.2 _ hv).2
    active := by
      obtain ⟨t,ht,hn⟩ := h.active_trace hc hn
      exact ⟨t,ht,by rwa [h.arc_agrees a ht]⟩
  }
  refine ⟨q,?_⟩
  change 0 < wedge (F.eval (h.sectArc a (0,0,0))) (deriv h.B.point 0)
  rw [h.arc_agrees a ⟨le_rfl,h.pos.le⟩,h.start,←h.vel,(h.B.pointD 0).deriv,h.B.normal]
  exact h.B.norm_pos



theorem active_rate (hc : F.PeriodicOrbit Γ) (hn : ∃ q, F.trace q ≠ 0)
    (hd : deriv (h.P (Flow.coefficients F)) 0=1) :
    fderiv ℝ (h.family (perturb F (Affine.const 1))) (0,0) (0,1) ≠ 0 := by
  let a := Affine.const 1
  obtain ⟨q,hq⟩ := h.trace_tour hc hn (Subset.refl Γ) a
  have he : slice (h.family (perturb F a)) 0 = h.P (Flow.coefficients F) - id := by
    ext t
    simp only [slice,family,input,disp,perturb_zero,Pi.sub_apply,id_eq,P]
  have hh : deriv (slice (h.family (perturb F a)) 0) 0=0 := by
    rw [he,deriv_sub (differentiableAt_of_deriv_ne_zero (hd.trans_ne one_ne_zero))
      differentiableAt_id,deriv_id,hd,sub_self]
  have hz : h.family (perturb F a) (0,0)=0 := by rw [family,input_zero,h.disp_origin]
  have hs := (q.tour hz hh hq.ne').sign (s:=1) (by simp [a])
  exact right_ne_zero_of_mul hs.ne'

end FourCycles.Retention.Section

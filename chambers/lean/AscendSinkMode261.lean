import AscendBound261
import AscendNegativeVariation261

/-! The two sink sectors share the ordered original pressure.
Three distinct roots are simple if every cubic contact has the
correct sign. In the positive index sector this last test comes
from the pinned physical flight construction. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Saddle Restoration Confinement One.Stable
open ChamberSourceVariation (affine ray)
variable {p : Params} {a : Plane → Plane} {m : Plane} {L R x y : ℝ}

def SinkMode (p : Params) := p.admissible ∨
  (0<p.A ∧ -(1/2)<p.q ∧ p.q<0 ∧ 0≤p.θ ∧ 0<p.α)

namespace SinkMode
variable (h : SinkMode p)
include h

theorem range : p.saddleRange := by
  rcases h with h|⟨ha,hl,hq,_⟩
  · exact p.saddleRange_of_positive h.1 h.2.1.1 (by linarith only [h.2.1.2.1])
  exact ⟨ha,by unfold Params.k;linarith,hq.ne,by linarith⟩
theorem low : 2*p.q-1≤0 := by
  rcases h with h|h
  · linarith only [h.2.1.2.1]
  linarith only [h.2.2.1]

theorem start : ray p a=Variation.ray p a := by
  funext z
  simp [ray,Variation.ray,affine,Params.vary,max_eq_right h.low]

theorem derivatives (hs : AnalyticAt ℝ a 0) (hy : 0<(a 0).2) (hm : p.field.attractingFocus (a 0))
    (hr : HasRay p.field (a 0) x) (hz : slice (ray p a) 0 x=0) (hd : deriv (slice (ray p a) 0) x=0) :
    0<Db (ray p a) x ∧ (iteratedDeriv 2 (slice (ray p a) 0) x=0 → deriv (ratio (ray p a)) x<0) := by
  rw [h.start] at hz hd ⊢
  rcases h with h|⟨ha,hl,hq,ht,hα⟩
  · exact Variation.ray_derivatives h hs hy hm hr hz hd
  exact ChamberNegativeVariation.ray_derivatives ha hl hq ht hα hs hy hm.1.1 hr hz hd

theorem order (hs : AnalyticAt ℝ a 0) (hy : 0<(a 0).2) (hm : p.field.attractingFocus (a 0))
    (hr : HasRay p.field (a 0) x) (hr' : HasRay p.field (a 0) y)
    (hz : slice (ray p a) 0 x=0) (hd : deriv (slice (ray p a) 0) x=0)
    (hz' : slice (ray p a) 0 y=0) (hd' : deriv (slice (ray p a) 0) y=0) (hxy : x<y) :
    ratio (ray p a) y<ratio (ray p a) x := by
  rw [h.start] at hz hd hz' hd' ⊢
  rcases h with h|⟨ha,hl,hq,ht,hα⟩
  · exact Variation.ray_order h hs hy hm hr hr' hz hd hz' hd' hxy
  exact ChamberNegativeVariation.ray_order ha hl hq ht hα hs hy hm.1.1 hr hr' hz hd hz' hd' hxy

end SinkMode

theorem sink_bound (hcub : SinkMode p) (hm : p.field.attractingFocus m) (hy : 0<m.2)
    (hh : ∀ r∈Icc L R, HasRay p.field m r)
    (hl : delta p.field m L<0) (hu : delta p.field m R≠0)
    (hc : ∀ x, Triple (delta p.field m) L R x → 0 < iteratedDeriv 3 (delta p.field m) x) :
    ¬FourCountingMultiplicity (delta p.field m) L R := by
  intro hf
  obtain ⟨a,ha,hs,he⟩ := lane_branch hcub.range hy hm.1
  let D := ray p a
  have hb : slice D 0=delta p.field m := slice_eq ha
  have hr (r : ℝ) (ht : r∈Icc L R) : AnalyticAt ℝ D (r,0) ∧
      ∀ᶠ u in 𝓝 (r,(0:Plane)), HasRay (affine p u.2).field (a u.2) u.1 :=
    regular_ray (lane_smooth p).contDiffAt.analyticAt hs
      (by simpa [ha] using hh _ ht) (by simpa [ha] using hm.1.1)
  have hret : ∀ᶠ t in 𝓝 (0:Plane), ∀ r∈Icc L R, HasRay (affine p t).field (a t) r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r ht
    have hc : ContinuousAt (fun q : Plane × ℝ => (q.2,q.1)) (0,r) := continuousAt_snd.prodMk continuousAt_fst
    exact hc.eventually (hr r ht).2
  have hpos : 0<(a 0).2 := by rwa [ha]
  have he' : p.field.eval (a 0)=0 := by rw [ha];exact hm.1.1
  have hray (x : ℝ) (h : Neutral (slice D 0) L R x) : HasRay p.field (a 0) x := by
    rw [ha]
    exact hh _ (Ioo_subset_Icc_self h.1.1)
  have hs' : p.field.attractingFocus (a 0) := by rwa [ha]
  have ht (x : ℝ) (h : Neutral (slice D 0) L R x) :=
    hcub.derivatives hs hpos hs' (hray x h) h.1.2 h.2
  rw [←hb] at hl hu hf hc
  have hspl : SplittingData D L R := ⟨fun r hx => (hr r hx).1.contDiffAt,hl,hu,hf,fun r h => (ht r h).1,
    fun x y h k hxy => hcub.order hs hpos hs'
      (hray x h) (hray y k) h.1.2 h.2 k.1.2 k.2 hxy,
    fun r h _ => (ht r h.1).2 h.2⟩
  rcases split hspl with ⟨x,hx,h₀,h₁,h₂,h₃⟩|hf'
  · exact (hc x ⟨⟨⟨hx,h₀⟩,h₁⟩,h₂⟩).not_ge h₃
  have hnear := hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds hpos)
  obtain ⟨u,hu,hy',he'',hh'⟩ := (hf'.and_eventually (hnear.and (he.and hret))).exists
  exact no_four hy' he'' hh' hu.2

private theorem sink_return {P : ℝ → ℝ} (hp : p.admissible) (he : p.nonexceptional)
    (h : p.contactAt P x) : 0 < iteratedDeriv 3 (P-id) x := by
  have hn := single_orbit p hp he P x h
  obtain ⟨_,_,_,_,_,_,hret,_⟩ := h
  rw [displacement_higher (n:=3) (by decide) hret.smooth]
  exact hn

theorem sink_cubic (hp : p.admissible) (he : p.nonexceptional)
    (hm : p.field.attractingFocus m) (hy : 0<m.2)
    (hh : HasRay p.field m x) (h : Triple (delta p.field m) L R x) :
    0 < iteratedDeriv 3 (delta p.field m) x := by
  obtain ⟨G,hg,hr⟩ := hh.orbit hm.1.1 (sub_eq_zero.mp h.1.1.2)
  have hs : launch m x∈G∩markRay m := hg.symm ▸ mem_singleton _
  have hv := periodic_inside hr.periodic hm.1 (horiz p) hs.1
  have hu := upper_orbit hr.periodic hv hm.1.1 hy
  have h₁ := (contact_iff_displacement (hh.regular hm.1.1).1.contDiffAt).mpr ⟨h.1.1.2,h.1.2,h.2⟩
  have hh' : p.contactAt (rayReturn p.field m) x := ⟨m,G,hy,hm,hu,hv,hr,h₁⟩
  exact sink_return hp he hh'

end Chambers.Ascend

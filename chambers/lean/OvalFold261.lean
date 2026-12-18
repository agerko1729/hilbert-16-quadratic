import OvalWing261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Offset (Raw)
open Tests (chart)
open FourCycles (ReturnAt Surrounds launch rayReturn)
variable {p : Raw} {m : Plane} {x : ℝ}

theorem Wing.fold (h : Wing p m) {G : Set Plane} {P : ℝ → ℝ} {r : ℝ}
    (hs : Surrounds G m) (hr : ReturnAt (chart p).field G P r) (hn : deriv P r=1) :
    ∃ x > 0, launch m x∈G ∧ (chart p).field.FirstHit (FourCycles.markRay m) (launch m x) (launch m x) ∧
      deriv (rayReturn (chart p).field m) x=1 ∧ iteratedDeriv 2 (rayReturn (chart p).field m) x<0 ∧
      ∀ H, (chart p).field.PeriodicOrbit H → Surrounds H m → G=H := by
  obtain ⟨w⟩ := h.roots
  obtain ⟨z,hz,hn',⟨t,ht,hper⟩,e⟩ := hr.1
  let L : FourCycles.Loop (chart p).field := ⟨z,hz,hn',t,ht,hper⟩
  obtain ⟨l⟩ := FourCycles.NestAnnulus.radius L (chart p).hor_T h.station (e.symm ▸ hs)
  have hM : launch m l.r ∈ G := e ▸ l.hit
  have hh := FourCycles.Perko.Chart.selfHit h.station l.pos hr.1 hs hM
  have hd := ((FourCycles.Perko.Chart.ray_at h.station h.high l.pos hr.1 hM hh).deriv_eq hr).trans hn
  have hy := mul_pos (h.scale w) l.pos
  have hh' := w.hit_map (h.scale w) hh
  have ht := FourCycles.Conjugacy.surrounds_map w.change.map hs
  have hu : launch (w.change.map m) (w.change.scale*l.r) ∈ w.change.map '' G := ⟨_,hM,w.launch_map _⟩
  have hf := FourCycles.Perko.Chart.ray_at (h.top w) (h.north w) hy (w.change.periodic hr.1) hu hh'
  obtain ⟨he,hde⟩ := FourCycles.DoubleParams.ray_derivs w (h.scale w) h.station h.high l.pos hh
  obtain ⟨hv,ha⟩ := ChamberInputs.positive_contact (h.regular w) h.lo h.hi (h.short w) (h.top w)
    (h.north w) (h.trace w) ht hf (he.symm.trans hd) hy hu
  refine ⟨l.r,l.pos,hM,hh,hd,hde.symm ▸ mul_neg_of_pos_of_neg (h.scale w) hv,?_⟩
  intro H hH hS
  apply w.change.map.injective.image_injective
  exact ha _ (w.change.periodic hH) (FourCycles.Conjugacy.surrounds_map w.change.map hS)

end Chambers.Fence
namespace ChamberInputs
open FourCycles FourCycles.DoubleParams FourCycles.Perko.Chart
theorem tipped_disappears {p : Perko.Chart} {a : Plane} {x : ℝ}
    (he : p.field.eval a = 0) (hy : 0 < a.2) (hx : 0 < x) (hh : SelfHit p.field a x)
    (hd : deriv (rayReturn p.field a) x = 1) (hc : iteratedDeriv 2 (rayReturn p.field a) x < 0) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x), z.1 < 0 → rayReturn (p.tipped z.1).field a z.2 < z.2 := by
  have hh' : SelfHit (p.tipped 0).field a x := by rwa [tipped_zero]
  have hr := tipped_ray_of_hit he hy hx hh'
  have hw := (tipped_regular_ray he hr).1
  have hi := tipped_increases he hy hx hh'
  have h : Confinement.HasRay p.field a x := by rwa [tipped_zero] at hr
  have hP := (h.regular he).1
  let D := rayReturn p.field a - id
  have hD : D x=0 := sub_eq_zero.mpr (rayReturn_eq hx hh)
  have hD' : deriv D x=0 := (Moving.gap_derivs hP).1.trans (sub_eq_zero.mpr hd)
  have hD'' : deriv (deriv D) x < 0 := (Moving.gap_derivs hP).2.trans_lt hc
  have h₀ : ∀ᶠ r in 𝓝 x, p.tippedGap a (0,r) ≤ 0 := by
    filter_upwards [local_maximum (hP.sub analyticAt_id) hD hD' hD''] with r h
    unfold tippedGap
    rw [tipped_zero]
    exact h
  filter_upwards [disappears hw h₀ hi] with z hz hn
  exact sub_neg.mp (hz hn)

end ChamberInputs

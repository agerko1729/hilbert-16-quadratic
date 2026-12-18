import SkiesPush261

/-! Trapping and continued occupation of the other side as
the weak mark moves farther along the reciprocal conic. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Drift
open Chambers.Affine Wheel
variable (d : Drift) {x : Plane} {p P : ℝ}
theorem open_edge : IsOpen d.edge := isOpen_lt continuous_const (continuous_snd.add continuous_const)
theorem maps (p P : ℝ) (h : x∈d.strip) : d.map p P x∈d.strip := by simpa [strip,Y_map] using h

namespace Good
variable {d} (h : d.Good p)
include h

theorem cMap (hy : 0<d.Y x) : ContinuousAt (d.map p P) x := by
  have hz : 0<d.Z x := one_div_pos.mpr hy
  have hh := (H_pos (add_pos hz h.hp)).ne'
  have hc : ContinuousAt d.Z x := (continuousAt_const.div (continuous_snd.add continuous_const).continuousAt hy.ne')
  have h₁ : ContinuousAt (fun t=>H (d.Z t) p) x := (hc.add continuousAt_const).sqrt
  have h₂ : ContinuousAt (fun t=>H (d.Z t) P) x := (hc.add continuousAt_const).sqrt
  have hx := hz.ne'
  unfold map pos V U;fun_prop (disch := assumption)

theorem cSpeed (hg : d.Good P) (hy : 0<d.Y x) :
    ContinuousAt (fun t=>d.speed p P (d.Z t) (d.V p t)) x := by
  have hz : 0<d.Z x := one_div_pos.mpr hy
  have hh := (H_pos (add_pos hz h.hp)).ne'
  have hc : ContinuousAt d.Z x := (continuousAt_const.div (continuous_snd.add continuous_const).continuousAt hy.ne')
  have h₁ : ContinuousAt (fun t=>H (d.Z t) p) x := (hc.add continuousAt_const).sqrt
  have h₂ : ContinuousAt (fun t=>H (d.Z t) P) x := (hc.add continuousAt_const).sqrt
  have hx := hz.ne'
  have ha := pow_ne_zero 2 hx
  have hb := mul_ne_zero hx hh
  have hp₂ := mul_ne_zero two_ne_zero (add_pos hz h.hp).ne'
  have hp₃ := mul_ne_zero two_ne_zero (H_pos (add_pos hz hg.hp)).ne'
  unfold speed F J D V U;fun_prop (disch := assumption)

theorem smooth (hg : d.Good P) {z : ℝ→Space} {t : ℝ}
    (hz : Trajectory (d.f p) z) (hw : 0<(z t).2) (hy : 0<d.Y (affine (z t))) :
    DifferentiableAt ℝ (d.map p P ∘ affine ∘ z) t ∧ ContinuousAt (deriv (d.map p P ∘ affine ∘ z)) t := by
  have hr := (hz.affine_rate hw.ne').continuousAt
  let V := fun s => (z s).2 • d.speed p P (d.Z (affine (z s))) (d.V p (affine (z s)))
  have hv : ContinuousAt V t := hz.cont.snd.continuousAt.smul ((h.cSpeed hg hy).comp (f:=affine ∘ z) hr)
  have he : deriv (d.map p P ∘ affine ∘ z) =ᶠ[𝓝 t] V := by
    filter_upwards [hr.eventually_mem (d.open_edge.mem_nhds hy)] with u hu
    exact (h.rate (x:=affine ∘ z) hg hu (hz.affine_rate (hz.height_pos hw u).ne')).deriv
  exact ⟨(h.rate (x:=affine ∘ z) hg hy (hz.affine_rate hw.ne')).differentiableAt,hv.congr_of_eventuallyEq he⟩

variable {K : Set Plane}

theorem moves (hp : p≤P) (hk : Guard (d.f p) K)
    (hS : ∀x∈closure (inner K),x∈d.strip ∧ 0≤d.L x) :
    Transfer.Moves (d.f P) (d.f p) (d.map P p) d.edge (d.map p P '' closure (inner K)) K := by
  have hg := h.up hp
  refine ⟨d.open_edge,h.starts.1,d.zero_map _ _,hg.cMap h.starts.1,?_,?_,?_,fun _ hz _=>hg.smooth h hz,?_⟩
  · exact hk.compact_inner.image_of_continuousOn (fun x hx=>(h.cMap (hS _ hx).1.1).continuousWithinAt)
  · rintro _ ⟨x,hx,rfl⟩; exact (d.maps _ _ (hS _ hx).1).1
  · intro x hx hu; exact ⟨_,hu,hg.inverse h hx⟩
  intro z hz t hw hx
  obtain ⟨x,hx,he⟩ := hx
  have hs := hS _ hx
  have hy := he ▸ d.maps p P hs.1
  have hl : 0≤d.L (d.map P p (affine (z t))) := by rw [←he,h.inverse hg hs.1.1];exact hs.2
  have hr := h.inward hp hy hl
  have hv := (hg.rate (x:=affine ∘ z) h hy.1 (hz.affine_rate hw.ne')).deriv
  change deriv (d.map P p ∘ affine ∘ z) t = _ at hv
  rw [hv]
  unfold wedge at *
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,comp_apply]
  linarith only [mul_nonneg hw.le hr]

theorem around (hk : (field (d.f p)).PeriodicOrbit K) (hs : K⊆d.strip) : FourCycles.Surrounds K 0 := by
  obtain ⟨q,⟨hq,_⟩,hm,_⟩ := FourCycles.periodic_orbit_mark hk
  obtain ⟨x,hx,hy⟩ := Collar.meet hm (v:=(1,0)) (by simp)
  have he : x.2=q.2 := by simpa [wedge,sub_eq_zero] using hy
  have hq' : q∈d.strip := by simpa [strip,Y,he] using hs hx
  rw [field_eval] at hq
  by_cases hz : q=0
  · rwa [hz] at hm
  exact ((h.stop hq' hz (by simp [spin,hq,wedge])).2 (by rw [hq];rfl)).elim

theorem slide (hp : p≤P) (hc : Binest.Circle (d.f p) 0 K) (ht : 0<tr (d.f P) 0)
    (hfin : (zeros (d.f P)).Finite) (hS : ∀x∈closure (inner K),x∈d.strip ∧ 0≤d.L x) :
    Tests.Present (field (d.f P)) 0 := by
  have hg := h.up hp
  have hk := periodic_guard (h.rotor hc.focus) h.positive hc.orbit hc.around
  have hu : d.map p P '' closure (inner K) ⊆ d.strip := by rintro _ ⟨x,hx,rfl⟩; exact d.maps _ _ (hS _ hx).1
  obtain ⟨G,hG,hg'⟩ := (h.moves hp hk hS).orbit hk (fun _ hx=>hc.moving hx)
    (hg.rotor (h.preserved hc.focus hp ht.le)) hfin hg.positive ht (fun _ hx=>hg.stop (hu hx))
  exact .inr ⟨G,hG,hg.around hG (hg'.trans hu)⟩

end Good
end Chambers.Skies.Drift
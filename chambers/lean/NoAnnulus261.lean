import CompactCycles261
import Retain261

/-! In the absence of nonhyperbolic equilibria and saddle circuits,
all periodic images are isolated, even when they are not known to
be hyperbolic. An annular family would have an outermost point by
period compactness. Analytic section continuation at that point
contradicts strict convexity of the squared radius. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Annulus

variable {f : Coeff} {G : Set Plane} {p : Plane}

def continuum (f : Coeff) :=
  {p : Plane | ∃ G, (field f).PeriodicOrbit G ∧ G ∉ (field f).cycles ∧ p ∈ G}

theorem shift_lift (h : (field f).PeriodicOrbit G) (hp : p ∈ G) :
    ∃ z T, ClosedOrbit f z T ∧ affine (z 0) = p := by
  obtain ⟨z,T,hz,he⟩ := Lift.of_periodic h
  obtain ⟨t,ht⟩ := he.symm.subset (Set.mem_image_of_mem Lift.up hp)
  refine ⟨_,T,hz.shift t,?_⟩
  simp [ht]

theorem compact_continuum (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (h₃ : ¬circuit f) :
    IsCompact (continuum f) := by
  apply isCompact_iff_ultrafilter_le_nhds'.2
  intro l hl
  have hz : ∀ᶠ p in (l : Filter Plane), ∃ z T, ClosedOrbit f z T ∧ affine (z 0) = p := by
    filter_upwards [hl] with p hp
    obtain ⟨G,hG,_,hp⟩ := hp
    exact shift_lift hG hp
  obtain ⟨z,h⟩ := hz.choice
  obtain ⟨T,hT⟩ := h.choice
  obtain ⟨x,P,hP,hx⟩ := Limit.compact_cycles h₁ h₂ h₃ tendsto_const_nhds (hT.mono fun _ h => h.1)
  have hw := (hP.interior 0).ne'
  have hc : ContinuousAt affine (x 0) := by unfold affine; fun_prop
  have he : (l : Filter Plane) ≤ 𝓝 (affine (x 0)) :=
    tendsto_id'.mp ((hc.tendsto.comp (hx 0)).congr' (hT.mono fun _ h => h.2))
  refine ⟨affine (x 0),⟨_,hP.projects,?_,mem_range_self _⟩,he⟩
  intro hcyc
  obtain ⟨_,V,hV,hs,hu⟩ := ((field f).mem_cycles_iff_pointIsolated _).1 hcyc
  have hv : ∀ᶠ p in (l : Filter Plane), p ∈ V := he (hV.mem_nhds (hs (mem_range_self 0)))
  obtain ⟨p,hp,G,hG,hneg,hmem⟩ := (hv.and hl).exists
  exact hneg ((hu G hG ⟨p,hmem,hp⟩).symm ▸ hcyc)

theorem section_at (h : (field f).PeriodicOrbit G) (hp : p ∈ G) :
    ∃ s : FourCycles.Retention.Section (field f) G, s.B.pt = p := by
  obtain ⟨z,hz,⟨a,b,hab⟩,⟨T,hT,hper⟩,rfl⟩ := h
  obtain ⟨t,rfl⟩ := hp
  let x := fun s => z (s+t)
  have he : range x = range z := by
    apply Subset.antisymm
    · rintro _ ⟨s,rfl⟩; exact mem_range_self _
    · rintro _ ⟨s,rfl⟩; exact ⟨s-t,by simp [x]⟩
  have hx : Periodic x T := fun s => by dsimp [x]; rw [add_right_comm,hper]
  let L : FourCycles.Loop (field f) :=
    ⟨x,hz.shift t,⟨a-t,b-t,by simpa [x] using hab⟩,T,hT,hx⟩
  obtain ⟨P,hP,hper',hno⟩ := FourCycles.Retention.first_period L
  obtain ⟨S,hS,_⟩ := FourCycles.Retention.section_of_arc (Γ := range z) hP
    (fun s _ => hz.shift t s) (L.regular 0) (by simpa [L,x] using hper' 0)
    (by simpa only [L,zero_add,he] using hper'.image_Icc hP 0) hno
  exact ⟨S,by rw [←S.start,hS]; simp⟩

def isolated (f : Coeff) : Set Plane := ⋃ i : (field f).cycles, i.val

theorem isolated_closed (f : Coeff) : IsClosed (isolated f) := by
  have : Finite (field f).cycles := (Affine.cycles_finite f).to_subtype
  exact isClosed_iUnion_of_finite (fun i => (FourCycles.Rotation.compact_orbit i.2.1).isClosed)

theorem line_extension (h : (field f).PeriodicOrbit G) (hn : G ∉ (field f).cycles)
    (s : FourCycles.Retention.Section (field f) G) :
    ∀ᶠ x in 𝓝 (0:ℝ), s.B.point x ∈ continuum f := by
  let c := FourCycles.Flow.coefficients (field f)
  have ha : AnalyticAt ℝ (fun x => s.disp (c,x)) (0:ℝ) :=
    (show AnalyticAt ℝ s.disp (c,0) from s.analytic_disp).comp
      (f := fun x : ℝ => (c,x)) (analyticAt_const.prod analyticAt_id)
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with he | he
  swap
  · exact (hn ((s.cycle_iff_isolated h).2 he)).elim
  have hpt : s.B.point 0 ∉ isolated f := by
    intro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have eqn : G = i.val := h.eq_of_mem i.2.1 (by simpa using s.pt_mem) hi
    exact hn (eqn.symm ▸ i.2)
  have ho := s.near_orbit isOpen_univ (subset_univ _)
  have hc : ContinuousAt (fun x : ℝ => (c,x)) 0 := by fun_prop
  have hv := (s.B.smooth_point.continuous.tendsto 0).eventually
    ((isolated_closed f).isOpen_compl.mem_nhds hpt)
  filter_upwards [he,hc.eventually ho,hv] with x he hh hne
  obtain ⟨Γ,hΓ,_,hset⟩ := hh he
  have hp : s.B.point x ∈ Γ :=
    (show s.B.point x ∈ Γ ∩ s.B.sectionSet s.d by rw [hset]; exact mem_singleton _).1
  exact ⟨Γ,hΓ,fun h => hne (mem_iUnion_of_mem (⟨Γ,h⟩:(field f).cycles) hp),hp⟩

theorem no_continuum (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (h₃ : ¬circuit f) :
    continuum f = ∅ := by
  by_contra he
  have hc : Continuous Affine.sq := by unfold Affine.sq; fun_prop
  obtain ⟨p,⟨G,hG,hn,hp⟩,hmax⟩ := (compact_continuum h₁ h₂ h₃).exists_isMaxOn
    (nonempty_iff_ne_empty.mpr he) hc.continuousOn
  obtain ⟨s,hs⟩ := section_at hG hp
  have hw := line_extension hG hn s
  have hv : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  obtain ⟨ε,hε,hv⟩ := (nhdsGT_basis 0).eventually_iff.mp
    ((hw.and (hv.eventually hw)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,ht'⟩ := exists_between hε
  have hx := hmax (hv ⟨ht,ht'⟩).1
  have hy := hmax (hv ⟨ht,ht'⟩).2
  have hpos := mul_pos (sq_pos_of_pos ht) s.B.norm_pos
  have he : Affine.sq (s.B.point t) + Affine.sq (s.B.point (-t)) =
      2 * Affine.sq p + 2 * t^2 * s.B.normSq := by
    simp [FourCycles.Retention.Chart.point,FourCycles.Retention.Chart.dir,
      FourCycles.Retention.Chart.normSq,hs,Affine.sq]
    ring
  change Affine.sq (s.B.point t) ≤ Affine.sq p at hx
  change Affine.sq (s.B.point (-t)) ≤ Affine.sq p at hy
  linarith

theorem orbit_isolated (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f) (h₃ : ¬circuit f)
    (h : (field f).PeriodicOrbit G) : G ∈ (field f).cycles := by
  by_contra hn
  have hG : G.Nonempty := by obtain ⟨z,_,_,_,rfl⟩ := h; exact range_nonempty _
  obtain ⟨p,hp⟩ := hG
  have he : p ∈ continuum f := ⟨G,h,hn,hp⟩
  rw [no_continuum h₁ h₂ h₃] at he
  exact he

end Chambers.Annulus

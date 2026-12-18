import FourCycles.WeakReverse
import FourCycles.StableEntry
import FourCycles.CycleIsolation

/-! In a horizontal chart a strong focus rules out a period annulus.
The ray count works even at multiple zeros of the displacement. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
variable {F : FourCycles.Field} {m : Plane} {r : ℝ} {G : Orbit}

theorem strong_sign (hg : m∈F.good) (ht : F.trace m ≠ 0) :
    ∀ᶠ x in 𝓝 (0:ℝ), HasRay F m x → delta F m x ≠ 0 := by
  rcases lt_or_gt_of_ne ht with ht|ht
  · exact (sink_sign ⟨hg,ht⟩).mono fun x h hh => (h hh).ne
  exact (source_sign hg ht).mono fun x h hh => (h hh).ne'

theorem isolated (hg : m∈F.good) (ht : F.trace m ≠ 0) (hr : 0<r)
    (hd : ∀ x∈Ioc 0 r, HasRay F m x) :
    ∀ᶠ x in 𝓝[≠] r, delta F m x ≠ 0 := by
  obtain ⟨x,hx,hh⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x∈Ioc 0 r from Ioc_mem_nhdsGT hr).and
    ((strong_sign hg ht).filter_mono nhdsWithin_le_nhds)).exists
  have han : AnalyticOnNhd ℝ (delta F m) (Ioc 0 r) :=
    fun y hy => ((hd y hy).regular hg.1).1.sub analyticAt_id
  by_contra h
  exact hh (hd x hx) (han.eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_Ioc ⟨hr,le_rfl⟩ h hx)

def axis (m : Plane) : Retention.Chart := ⟨m,(0,-1),by simp⟩
theorem axis_eq (m : Plane) : (axis m).point = launch m := by
  funext s
  ext <;> simp [axis,Retention.Chart.point,Retention.Chart.dir,launch]

theorem ray_isolated (hp : F.PeriodicOrbit G) (hg : m∈F.good)
    (hv : F.T (1,0)=0) (hr : 0<r) (hG : launch m r∈G)
    (hh : ∀ᶠ x in 𝓝[≠] r, delta F m x ≠ 0) : G∈F.cycles := by
  have hs := periodic_inside hp hg hv hG
  have h := disk_return hp hs hg.1 hv hr hG r ⟨hr,le_rfl⟩
  have h₁ : FourCycles.wedge (F.eval ((axis m).point r)) (axis m).dir ≠ 0 := by
    rw [axis_eq]
    simpa [FourCycles.wedge,axis,Retention.Chart.dir] using h.start
  have he : ∀ᶠ x in 𝓝 r, 0<x ∧ (delta F m x = 0 → x=r) := by
    filter_upwards [eventually_nhdsWithin_iff.mp hh,Ioi_mem_nhds hr] with x h₁ h₂
    exact ⟨h₂,fun h₃ => by_contra fun h₄ => h₁ h₄ h₃⟩
  obtain ⟨l,u,hi,hj⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨V,ho,hv',hU⟩ := Retention.crossing_open hp (by rwa [axis_eq]) hi h₁
  apply (F.mem_cycles_iff_pointIsolated G).mpr
  refine ⟨hp,V,ho,hv',?_⟩
  intro K hk hK
  rw [axis_eq] at hU
  obtain ⟨_,hx,x,hz,rfl⟩ := hU K hk hK
  have ht := periodic_fixed hk (periodic_inside hk hg hv hx) hg.1 hv (hj hz).1 hx
  have he := (hj hz).2 (sub_eq_zero.mpr ht)
  exact hk.eq_of_mem hp (he ▸ hx) hG

theorem strong_orbit (hp : F.PeriodicOrbit G) (he : F.eval m=0)
    (hv : F.T (1,0)=0) (ht : F.trace m≠0) (hs : Surrounds G m) : G∈F.nest m := by
  obtain ⟨u,_,hu,hm⟩ := launches hp hs
  have hg : m ∈ F.good := by
    obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hp
    exact enclosed_good (L:=⟨z,hz,hu,T,hT,hp⟩) hs he
  exact ⟨ray_isolated hp hg hv hu (hm true)
    (isolated hg ht hu (disk_return hp hs he hv hu (hm true))),he,hs⟩

def hits (F : FourCycles.Field) (m : Plane) :=
  {x | HasRay F m x ∧ delta F m x=0}

theorem hit_count (hg : m∈F.good) (hv : F.T (1,0)=0) (ht : F.trace m≠0) :
    (hits F m).encard ≤ (F.nest m).encard := by
  classical
  have hex (x : ℝ) : ∃ Γ : Orbit, x∈hits F m → Γ∈F.nest m ∧ Γ∩markRay m={launch m x} := by
    by_cases hx : x∈hits F m
    · obtain ⟨Γ,he,hp⟩ := hx.1.orbit hg.1 (sub_eq_zero.mp hx.2)
      have hm : launch m x ∈ Γ∩markRay m := he.symm ▸ mem_singleton _
      have hi := periodic_inside hp.periodic hg hv hm.1
      exact ⟨Γ,fun _ => ⟨strong_orbit hp.periodic hg.1 hv ht hi,he⟩⟩
    exact ⟨∅,fun h => (hx h).elim⟩
  choose Γ hΓ using hex
  apply Set.encard_le_encard_of_injOn (f := Γ) (fun x hx => (hΓ x hx).1)
  intro x hx y hy he
  have hh := (hΓ x hx).2
  rw [he,(hΓ y hy).2] at hh
  exact launch_injective m (singleton_injective hh.symm)

end Chambers.Ascend

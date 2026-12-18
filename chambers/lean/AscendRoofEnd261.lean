import AscendRoofCap261
import AscendRoofSource261

/-! A trajectory in a strict lower comparison region
cannot tend to either of its two infinity equilibria.
Use independent logarithmic weights at the two ends. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Roof
open FourCycles (Params)
variable {p : Params} (u : Roof p) {v : Space} {z : ℝ → Space}

theorem grows (hv : v=west ∨ v=u.arc.b) : ∃ n, 2<n ∧ 0<u.limitRate n v := by
  rcases hv with rfl|rfl
  · have hq := u.region.left
    refine ⟨3+1/p.q,by linarith [one_div_pos.mpr hq],?_⟩
    simp [limitRate,radial,hom,model,west]
    field_simp
    nlinarith only [hq,sq_pos_of_pos hq]
  have he : u.limitRate 2 u.arc.b=(1-2*p.k*slope u.arc.b)*u.arc.b.1.2 := by
    unfold limitRate
    rw [u.radial_eq u.arc.north.pole,u.arc.northern]
    unfold slope Params.k
    have h₂ := u.arc.north.upper.ne'
    field_simp;ring
  have ht : 0<u.limitRate 2 u.arc.b := by
    rw [he,u.keq]
    exact mul_pos (sub_pos.mpr (u.arc.north.shape (sub_pos.mpr u.arc.good.upper)
      u.arc.good.endneg).2.2.1) u.arc.north.upper
  have hc : Continuous (fun n => u.limitRate n u.arc.b) := by unfold limitRate;fun_prop
  exact (eventually_mem_nhdsWithin.and
    ((hc.continuousAt.eventually_mem (Ioi_mem_nhds ht)).filter_mono
      (show 𝓝[>] (2:ℝ)≤𝓝 2 from nhdsWithin_le_nhds))).exists

theorem finite_point (hf : (Limit.fixed (model p)).Finite) (hz : Trajectory (model p) z)
    (hs : ∀ᶠ t in atTop, z t∈u.inside) : ∃ v∈Limit.omega z, 0<v.2 := by
  by_contra! hn
  have he : ∀ v∈Limit.omega z, v.2=0 := fun v hv =>
    le_antisymm (hn v hv) (Limit.in_disk hz.solution hv).2
  obtain ⟨a,ha,hz',ht⟩ := Limit.end_eq hz.solution (Limit.equator_end hz.solution hf he)
  have hw : a.2=0 := he _ ht.mapClusterPt
  have hm := mem_closure_of_tendsto ht hs
  obtain ⟨n,hn,hpos⟩ := u.grows (u.fixed_cap hm hw ha hz')
  have hd := u.boundary_rate (n:=n) ht hw (u.limit_cap hm hw).1 (hs.mono fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hs.and (hd.eventually (Ioi_mem_nhds hpos)))
  have hr (s : ℝ) (hs : T≤s) := u.log_rate hz n s (hT _ hs).1.1 (hT _ hs).1.2.1 (hT _ hs).1.2.2
  have hh : MonotoneOn (u.barrier n ∘ z) (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun s h => (hr s h).continuousAt.continuousWithinAt)
      (fun s h => (hr s (interior_subset h)).differentiableAt.differentiableWithinAt)
    intro s hs
    have h := interior_subset hs
    rw [(hr s h).deriv]
    exact (hT s h).2.le.trans (u.le_rate (hT s h).1)
  have hstay : ∀ᶠ t in atTop,z t∈u.level n (u.barrier n (z T)) :=
    (eventually_ge_atTop T).mono fun t ht => ⟨hz.mem _,(hT _ ht).1,hh (show T≤T from le_rfl) ht ht⟩
  exact (u.away hn (mem_closure_of_tendsto ht hstay)).1.ne' hw

end Chambers.Bautin.Sky.Roof
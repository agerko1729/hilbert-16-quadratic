import AscendTerrace261

/-! A negative ordinary weak mark still has finitely
many exterior ray returns, also at a saddle connection. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable Confinement
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {m : Plane} {r x : ℝ} {G : Orbit}

theorem weak_count (hg : m∈p.field.good) (hf : ∀ x, 0<x → ∃ r∈Ioo 0 x, Confinement.delta p.field m r≠0) :
    (hits p.field m).Finite := by
  classical
  have hs (r : ℝ) (hr : 0<r) (hd : ∀ x∈Ioc 0 r, HasRay p.field m x) :
      ∀ᶠ x in 𝓝[≠] r, Confinement.delta p.field m x≠0 := by
    obtain ⟨x,hx,hh⟩ := hf r hr
    have han : AnalyticOnNhd ℝ (Confinement.delta p.field m) (Ioc 0 r) :=
      fun y hy => ((hd y hy).regular hg.1).1.sub analyticAt_id
    by_contra h
    exact hh (han.eqOn_of_preconnected_of_frequently_eq
      (g:=fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_Ioc ⟨hr,le_rfl⟩ h ⟨hx.1,hx.2.le⟩)
  have hv := horiz p
  have h : (hits p.field m).encard≤(p.field.nest m).encard := by
    have hex (x : ℝ) : ∃ Γ : Orbit, x∈hits p.field m → Γ∈p.field.nest m ∧ Γ∩markRay m={launch m x} := by
      by_cases hx : x∈hits p.field m
      · obtain ⟨Γ,he,hp⟩ := hx.1.orbit hg.1 (sub_eq_zero.mp hx.2)
        have hm : launch m x ∈ Γ∩markRay m := he.symm ▸ mem_singleton _
        have hi := periodic_inside hp.periodic hg hv hm.1
        have ht := ray_isolated hp.periodic hg hv hx.1.pos hm.1 (hs x hx.1.pos
          (disk_return hp.periodic hi hg.1 hv hx.1.pos hm.1))
        exact ⟨Γ,fun _ => ⟨⟨ht,hg.1,hi⟩,he⟩⟩
      exact ⟨∅,fun h => (hx h).elim⟩
    choose Γ hΓ using hex
    apply Set.encard_le_encard_of_injOn (f := Γ) (fun x hx => (hΓ x hx).1)
    intro x hx y hy he
    have hh := (hΓ x hx).2
    rw [he,(hΓ y hy).2] at hh
    exact launch_injective m (singleton_injective hh.symm)
  
  exact Set.finite_of_encard_le_coe (h.trans ((theorem_1_1 p.field).1 m))

theorem Well.weak_past (h : Well p m) (hf : (Limit.fixed (model p)).Finite)
    (ht : p.field.trace m=0) (hn : Hopf.first (model p) m<0) (hx : Cross p m x)
    (u : Flight p) : PastSign p m x := by
  have hh : (hits p.field m).Finite := by
    apply weak_count (enclosed_good hx.surrounds hx.zero)
    intro r hr
    obtain ⟨L,hL,hv⟩ := negative_test ((evalu _ _).symm.trans h.zero) ((trace _ _).symm.trans ht)
      ((determinant _ _).symm.trans_gt h.positive) hn hr
    exact ⟨L,hL,hv.ne⟩
  have hm : x∈hits p.field m := ⟨hx.ray,sub_eq_zero.mpr hx.fix⟩
  obtain ⟨y,⟨hr,hy⟩,hg⟩ := hh.isCompact.exists_isGreatest ⟨x,hm⟩
  have he : Cross p m y := ⟨hx.zero,hx.pos,hr,sub_eq_zero.mp hy⟩
  have hP := (h.outer hf he u).resolve_right (by
    rintro ⟨z,hz,hw⟩
    exact hz.not_ge (hg ⟨hw.ray,sub_eq_zero.mpr hw.fix⟩))
  rcases (hg hm).eq_or_lt with e|e
  · exact e.symm ▸ hP
  exact hP.below hx he e

end Chambers.Ascend
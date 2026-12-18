import CrowdStage261

/-! Generic determination of the regular inward portion.
The finite-avoidance argument uses the polynomial of
EllipticGeneric261. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F M reachTime code testField test_code test_factor line line_zero line_one
  line_hom line_factor finite_line finite_turn code_same same_left)
variable {f : Coeff} {a b t : ℝ} {s : Plane}

theorem Expedition.starting (h : Expedition a b f s) :
    ∃ g v, Expedition a b g v ∧ JoinedIn U f g ∧ code a g≠0 := by
  let k := testField a b
  let L := line f k
  have hc : Continuous L := by unfold L line;fun_prop
  have hl : Tendsto L (𝓝[≠] (0:ℝ)) (𝓝 f) := by
    have he : L 0=f := line_zero _ _
    rw [←he];exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hv : code a (line f k 1)≠0 := by rw [line_one];exact test_code h.pos
  have ht : ∀ᶠ t in 𝓝[≠] (0:ℝ), code a (L t)≠0 := by
    have hs := ((finite_line hv).sdiff (t:={0})).isClosed.isOpen_compl
    have he : ∀ᶠ t in 𝓝 (0:ℝ), t ∉ {t | code a (line f k t)=0} \ {0} := hs.mem_nhds (by simp)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hn he
    exact ht ⟨he,hn⟩
  obtain ⟨t,ht,hg,hj⟩ := (ht.and (hl.eventually (h.near.and (Duet.Hyper.near_join h.regular)))).exists
  have hz : vel (L t) 0=0 := by
    unfold L vel
    rw [line_hom,show hom f 0 1=0 from h.rotor.base];simp [k,testField,hom]
  obtain ⟨v,hv⟩ := hg hz (line_factor h.factor (test_factor _ _) _)
  exact ⟨_,v,hv,hj,ht⟩

theorem Expedition.generic (h : Expedition a b f s) :
    ∃ g v, Expedition a b g v ∧ JoinedIn U f g ∧ RegularTurn a b g v := by
  obtain ⟨k,_,hk,hj,hv⟩ := h.starting
  obtain ⟨g,v,hg,hs,hgj,hu⟩ := hk.avoid (finite_turn hv b)
  refine ⟨g,v,hg,hj.trans hgj,?_⟩
  intro t ht hy
  by_cases hn : code a (F a b g t)=0
  swap;exact .inr hn
  have he : code a (F a b k t)=0 := (code_same (same_left hs (M a b t))).symm.trans hn
  have hv : 0 ≤ tr (F a b g t) 0 := by
    rw [hg.toVenture.value];exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) hg.toVenture.falls.le
  rcases hu _ he ht.1 with ha|⟨z,hz,hd,hk⟩
  · exact .inl (ha.resolve_left hv.not_gt)
  rw [hg.toVenture.solo _ _ hz hd] at hk
  exact (hy.not_gt hk).elim

end Chambers.Fence.Crowd

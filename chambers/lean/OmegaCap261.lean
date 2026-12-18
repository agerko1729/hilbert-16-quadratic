import WheelMulti261

/-! A trapping region can touch the equator. Its forward limit
points are still finite when it admits at most one stationary
endpoint at infinity and that endpoint repels from the equator. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Limit
variable {f : Coeff} {z : ℝ → Space} {q : Space}

def edgeLimit (z : ℝ → Space) := omega z ∩ {q | q.2 = 0}

theorem omega_compact (h : Trajectory f z) : IsCompact (omega z) :=
  disk_compact.of_isClosed_subset isClosed_setOfPred_clusterPt (fun _ hp => in_disk h.solution hp)

theorem edgeLimit.compact_set (h : Trajectory f z) : IsCompact (edgeLimit z) :=
  (omega_compact h).inter_right (isClosed_eq continuous_snd continuous_const)

theorem edgeLimit.tangent (h : Trajectory f z) (hq : q ∈ edgeLimit z) (hm : compact f q ≠ 0) :
    ∃ p ∈ edgeLimit z, ∃ r ∈ edgeLimit z, primitive f p < primitive f q ∧ primitive f q < primitive f r := by
  obtain ⟨x,hx,he,ht⟩ := travels h.solution hq.1
  have hy := hx.trajectory (by rw [he]; exact hm)
  have hw (t : ℝ) : (x t).2 = 0 := by
    rcases (hy.mem t).2.eq_or_lt with he'|he'
    · exact he'.symm
    have hp := hy.height_pos he' 0
    rw [he,hq.2] at hp
    exact (lt_irrefl _ hp).elim
  have hb := hy.boundary_increase hw
  refine ⟨x (-1),⟨ht _,hw _⟩,x 1,⟨ht _,hw _⟩,?_,?_⟩
  · rw [←he]; exact hb (by norm_num : (-1:ℝ)<0)
  rw [←he]; exact hb zero_lt_one

theorem edgeLimit.stationary (h : Trajectory f z)
    (hu : ∀ q ∈ edgeLimit z, ∀ p ∈ edgeLimit z, compact f q = 0 → compact f p = 0 → q = p)
    (hq : q ∈ edgeLimit z) : compact f q = 0 := by
  have hc := edgeLimit.compact_set h
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn ⟨q,hq⟩ (continuous_primitive f).continuousOn
  obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn ⟨q,hq⟩ (continuous_primitive f).continuousOn
  have ha' : compact f a = 0 := by
    by_contra hn
    obtain ⟨p,hp,_,_,he,_⟩ := edgeLimit.tangent h ha hn
    exact he.not_ge (hmin hp)
  have hb' : compact f b = 0 := by
    by_contra hn
    obtain ⟨_,_,p,hp,_,he⟩ := edgeLimit.tangent h hb hn
    exact he.not_ge (hmax hp)
  rw [hu _ ha _ hb ha' hb'] at hmin
  by_contra hn
  obtain ⟨p,hp,_,_,he,_⟩ := edgeLimit.tangent h hq hn
  exact he.not_ge ((hmax hq).trans (hmin hp))

theorem edgeLimit.excluded (h : Trajectory f z) (hw : 0 < (z 0).2)
    (he : ∀ q ∈ edgeLimit z, radial f q < 0) : ∀ q ∈ omega z, 0 < q.2 := by
  have hr : Continuous (radial f) := by unfold radial hom; fun_prop
  let S := omega z ∩ {p | 0 ≤ radial f p}
  have hc : IsCompact S := (omega_compact h).inter_right (isClosed_le continuous_const hr)
  have hs (q : Space) (hq : q ∈ S) : 0 < q.2 :=
    lt_of_le_of_ne (in_disk h.solution hq.1).2 (fun hh => (he q ⟨hq.1,hh.symm⟩).not_ge hq.2)
  obtain ⟨d,hd,hS⟩ : ∃ d > (0:ℝ), ∀ q ∈ S, d < q.2 := by
    by_cases hn : S.Nonempty
    · obtain ⟨p,hp,hp'⟩ := hc.exists_isMinOn hn continuous_snd.continuousOn
      exact ⟨p.2/2,half_pos (hs _ hp),fun q hq => (half_lt_self (hs _ hp)).trans_le (hp' hq)⟩
    exact ⟨1,zero_lt_one,fun q hq => (hn ⟨q,hq⟩).elim⟩
  let P := disk ∩ {p : Space | 0 ≤ radial f p} ∩ {p | p.2 ≤ d}
  have hP : IsCompact P := (disk_compact.inter_right (isClosed_le continuous_const hr)).inter_right
    (isClosed_le continuous_snd continuous_const)
  have hlate : ∀ᶠ t in atTop, (z t).2 ≤ d → radial f (z t) < 0 := by
    by_contra hn
    have hm : ∃ᶠ t in atTop, z t ∈ P := (not_eventually.mp hn).mono fun t ht => by
      push Not at ht
      exact ⟨⟨h.mem t,ht.2⟩,ht.1⟩
    obtain ⟨q,hq,hq'⟩ := hP.exists_mapClusterPt_of_frequently hm
    exact (hS q ⟨hq',hq.1.2⟩).not_ge hq.2
  obtain ⟨a,ha⟩ := eventually_atTop.mp hlate
  let e := min d (z a).2
  have he' := lt_min hd (h.height_pos hw a)
  have h₀ : ∀ᶠ t in atTop, e ≤ (z t).2 := by
    filter_upwards [eventually_gt_atTop a] with t ht
    apply le_of_lt
    apply sub_pos.mp
    let L := fun t => (z t).2-e
    have hL (t : ℝ) : HasDerivAt L (-radial f (z t)*(z t).2) t := (h.W t).sub_const e
    apply FourCycles.Excursion.upcross (f:=L) ht (fun t _ => (hL t).differentiableAt) _
      (sub_nonneg.mpr (min_le_right _ _))
    intro t ht hh
    rw [(hL t).deriv]
    exact mul_pos (neg_pos.mpr (ha _ ht.1 ((sub_eq_zero.mp hh).trans_le (min_le_left _ _))))
      (h.height_pos hw t)
  exact fun q hq => he'.trans_le (omega_sub (isClosed_le continuous_const continuous_snd) h₀ hq)

end Chambers.Wheel

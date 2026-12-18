import WheelEnd261

/-!
# Compact limit sets with forward angular motion

If such a limit set avoids the origin and contains a regular
point it supplies a guard. This uses complete limit trajectories
and recurrence across cuts, without a planar limit-set theorem.
-/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f : Coeff} {z : ℝ → Space} {p : Plane}

def shadow (z : ℝ → Space) : Set Plane := affine '' omega z

structure Winding (f : Coeff) (z : ℝ → Space) : Prop extends Rotor f where
  track : Trajectory f z
  height : 0 < (z 0).2
  inside : ∀ q ∈ omega z, 0 < q.2
  outside : (0:Plane) ∉ shadow z
  rate : ∀ p ∈ shadow z, 0 ≤ spin f p

namespace Winding
variable (h : Winding f z)
include h

theorem compact_set : IsCompact (shadow z) := by
  have hc : IsCompact (omega z) := disk_compact.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ hp => in_disk h.track.solution hp)
  exact hc.image_of_continuousOn (fun p hp => (chart_cont (h.inside _ hp)).continuousWithinAt)

theorem through (hp : p ∈ shadow z) (hv : vel f p ≠ 0) : localArc f (shadow z) p := by
  obtain ⟨q,hq,rfl⟩ := hp
  obtain ⟨x,hx,he,ht⟩ := travels h.track.solution hq
  have hn : compact f (x 0) ≠ 0 := by
    rw [he]
    exact fun he => hv (finite_zero (h.inside q hq).ne' he).2
  exact ⟨x,hx.trajectory hn,h.inside _ (ht 0),congrArg affine he,fun t => ⟨_,ht t,rfl⟩⟩

theorem strict (hp : p ∈ shadow z) (hv : vel f p ≠ 0) : 0 < spin f p := by
  rcases (h.rate p hp).eq_or_lt with he|he
  · obtain ⟨x,hx,hw,rfl,ht⟩ := h.through hp hv
    have hmin : IsLocalMin (fun t => spin f (affine (x t))) 0 :=
      Eventually.of_forall fun t => he.symm.trans_le (h.rate _ (ht t))
    exact ((stopped h.toRotor hx hw he.symm) hmin.deriv_eq_zero).elim
  · exact he

theorem mark (hfin : (zeros f).Finite) (hp : p ∈ shadow z) (hv : vel f p ≠ 0) :
    ∃ v, Mark f (shadow z) v := by
  obtain ⟨x,hx,hw,rfl,ht⟩ := h.through hp hv
  have hpos := h.strict hp hv
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ q ∈ zeros f, q ≠ 0 → wedge q (affine (x s)) ≠ 0 := by
    apply hfin.eventually_all.mpr
    intro q hq
    by_cases hn : q = 0
    · exact Eventually.of_forall fun _ h => (h hn).elim
    have hd := line_d q (hx.affine_rate hw.ne')
    have he : ∀ᶠ s in 𝓝[>] (0:ℝ), wedge q (affine (x s)) ≠ 0 := by
      by_cases hv : wedge q (affine (x 0)) = 0
      · obtain ⟨k,hk⟩ := Equator.proportional hn hv
        have hu : wedge q (vel f (affine (x 0))) ≠ 0 := by
          intro he
          have he' : spin f (affine (x 0)) = 0 := by
            unfold spin; nth_rw 1 [hk]; rw [wedge_scale₁,he,mul_zero]
          exact hpos.ne' he'
        rw [wedge_scale₂] at hd
        exact (hd.eventually_ne (c:=0) (mul_ne_zero hw.ne' hu)).filter_mono (nhdsGT_le_nhdsNE 0)
      exact (hd.continuousAt.eventually_ne hv).filter_mono nhdsWithin_le_nhds
    exact he.mono fun _ h _ => h
  obtain ⟨s,hs⟩ := hs.exists
  refine ⟨_,ht s,?_⟩
  intro q hq hr
  apply h.strict hq
  intro hv
  exact hs q hv (fun he => h.outside (he ▸ hq)) hr.symm.zero

theorem late {P : Space → Prop} (hp : ∀ q ∈ omega z, ∀ᶠ x in 𝓝 q, P x) :
    ∀ᶠ t in atTop, P (z t) := by
  by_contra hn
  have hs : ∃ᶠ t in atTop, z t ∈ disk ∩ closure {p | ¬P p} :=
    (not_eventually.mp hn).mono fun t ht => ⟨h.track.mem t,subset_closure ht⟩
  obtain ⟨q,hq,hq'⟩ := (disk_compact.inter_right isClosed_closure).exists_mapClusterPt_of_frequently hs
  obtain ⟨_,h₁,h₂⟩ := mem_closure_iff_nhds.mp hq.2 _ (hp q hq')
  exact h₂ h₁

theorem covering (ha : Mark f (shadow z) p) (v : Plane) (hv : v ≠ 0) :
    passes f (shadow z) v := by
  by_contra hn
  obtain ⟨L,hL,h₀,hpos,hmat⟩ := ha.split h.outside hv hn
  obtain ⟨⟨_,⟨q,hq,rfl⟩,hq'⟩,_,⟨r,hr,rfl⟩,hr'⟩ :=
    ha.both (h.through ha.1 (spin_move ha.pos)) hpos
  let U := fun t => L (affine (z t))
  have hc : Continuous U := hL.comp (affine_cont h.track h.height)
  have hd : ∀ᶠ t in atTop, U t = 0 → 0 < deriv U t := by
    have he : ∀ᶠ t in atTop, U t = 0 → ∃ a k, matched L a k ∧
        L =ᶠ[𝓝 (affine (z t))] (fun x => k*wedge a x) ∧ 0 < k*wedge a (vel f (affine (z t))) := by
      apply h.late (P:=fun w => L (affine w) = 0 → ∃ a k, matched L a k ∧
        L =ᶠ[𝓝 (affine w)] (fun x => k*wedge a x) ∧ 0 < k*wedge a (vel f (affine w)))
      intro a ha'
      have hw := chart_cont (h.inside a ha')
      by_cases hzero : L (affine a) = 0
      swap
      · filter_upwards [(hL.continuousAt.comp hw).eventually_ne hzero] with x hx he
        exact (hx he).elim
      have he : affine a ∈ shadow z := ⟨a,ha',rfl⟩
      have hv := h.strict he (fun he' => h₀ _ he he' hzero)
      obtain ⟨k,hk,hm,hn⟩ := hmat _ he hzero
      have hstrict := hn.lt_of_ne' (mul_ne_zero hk hv.ne')
      have hl : Continuous (fun q => k*wedge (affine a) (vel f q)) := by
        unfold wedge vel hom; fun_prop
      have hs : ∀ᶠ q in 𝓝 (affine a), L =ᶠ[𝓝 q] fun x => k*wedge (affine a) x :=
        eventually_eventually_nhds.mpr hm
      filter_upwards [hw.tendsto.eventually hs,
        continuousAt_const.eventually_lt (hl.continuousAt.comp hw) hstrict] with q hq hq' _
      exact ⟨_,k,hm,hq,hq'⟩
    filter_upwards [he] with t ht hzero
    obtain ⟨a,k,_,he,hj⟩ := ht hzero
    have hw := h.track.height_pos h.height t
    have hq := h.track.affine_rate hw.ne'
    have hm := ((line_d a hq).const_mul k).congr_of_eventuallyEq
      (show U =ᶠ[𝓝 t] (fun t => k*wedge a (affine (z t))) from hq.continuousAt.tendsto.eventually he)
    rw [hm.deriv,wedge_scale₂,mul_left_comm]
    exact mul_pos hw hj
  obtain ⟨d,hd⟩ := eventually_atTop.mp hd
  obtain ⟨a,ha,ha'⟩ := visit hr (continuousAt_const.eventually_lt
    (hL.continuousAt.comp (chart_cont (h.inside r hr))) hr') d
  obtain ⟨b,hb,hb'⟩ := visit hq ((hL.continuousAt.comp (chart_cont (h.inside q hq))).eventually_lt
    continuousAt_const hq') a
  exact forbidden_down hc hb ha' hb' (fun t ht he => .inl (hd t (ha.le.trans ht.1) he))

theorem guard (hfin : (zeros f).Finite) (hp : p ∈ shadow z) (hv : vel f p ≠ 0) :
    Guard f (shadow z) := by
  obtain ⟨v,hv⟩ := h.mark hfin hp hv
  exact ⟨h.toRotor,h.compact_set,h.outside,fun _ hp hv => h.through hp hv,h.covering hv⟩
end Winding
end Chambers.Wheel

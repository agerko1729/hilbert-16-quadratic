import Ribbon261

/-! Oriented cuts including maxima or minima of two smooth barriers
when their intersection misses the candidate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Ribbon
open Chambers.Affine
variable {f : Coeff} {p : Plane} {S : Set Space} {L : Space → ℝ}

theorem rise {u : ℝ → ℝ} {a b : ℝ} (hc : Continuous u)
    (hd : ∀ t, u t = 0 → 0 < deriv u t) (ht : a < b) (ha : 0 ≤ u a) : 0 < u b := by
  by_contra! hb
  have ha' : ∃ c < b, 0 < u c := by
    rcases ha.eq_or_lt with he|he
    · obtain ⟨c,hc,hc'⟩ := ((rising_sign (hd a he.symm) he.symm).1.and (Ioo_mem_nhdsGT ht)).exists
      exact ⟨c,hc'.2,hc⟩
    exact ⟨a,ht,he⟩
  obtain ⟨c,hc',hc''⟩ := ha'
  have hb' : ∃ d > c, u d < 0 := by
    rcases hb.eq_or_lt with he|he
    · obtain ⟨d,hd,hd'⟩ := ((rising_sign (hd b he) he).2.and (Ioo_mem_nhdsLT hc')).exists
      exact ⟨d,hd'.1,hd⟩
    exact ⟨b,hc',he⟩
  obtain ⟨d,hd',hd''⟩ := hb'
  exact forbidden_down hc hd' hc'' hd'' fun t _ he => .inl (hd _ he)

def Sided (S : Set Space) (L : Space → ℝ) :=
  (∀ q ∈ S, 0 < L q) ∨ (∀ q ∈ S, L q < 0)

theorem cut (h : Ribbon f p S) (hc : ∀ q ∈ S, ContinuousAt L q)
    (hd : ∀ (z : ℝ → Space) t, z t ∈ S → HasDerivAt z (compact f (z t)) t →
      L (z t) = 0 → 0 < deriv (L ∘ z) t) : Sided S L := by
  have hm (z : ℝ → Space) (hz : Trajectory f z) (hs : ∀ t, z t ∈ S)
      (s t : ℝ) (hst : s < t) (hh : 0 ≤ L (z s)) : 0 < L (z t) := by
    have he : Continuous (L ∘ z) := continuous_iff_continuousAt.mpr
      fun t => (hc _ (hs t)).comp (hz.ode t).continuousAt
    exact rise he (fun t => hd _ _ (hs t) (hz.ode t)) hst hh
  rcases h with ⟨z,_,hz,_,rfl⟩|⟨N,_,rfl⟩
  · by_cases h : ∃ t, 0 ≤ L (z t)
    · obtain ⟨t,ht⟩ := h
      left; rintro _ ⟨s,rfl⟩
      obtain ⟨v,hv,he⟩ := hz.periodic.exists_mem_Ioc hz.pos s t
      rw [he]
      exact hm _ hz.toTrajectory (mem_range_self) _ _ hv.1 ht
    right; rintro _ ⟨s,rfl⟩; exact lt_of_not_ge fun hs => h ⟨s,hs⟩
  apply N.sided_of_order (fun _ ha => hc _ (N.knot_mem ha)) _ (fun _ _ _ e => hm _ e.orbit (N.track_mem e))
  intro q hq he
  have hs : HasDerivAt (fun _ : ℝ => q) (compact f q) 0 := by
    rw [(N.isSaddle hq).2.1]; exact hasDerivAt_const _ _
  have hh := hd _ _ (N.knot_mem hq) hs he
  simp [comp_def] at hh

theorem test (h : Ribbon f p S) (hc : ∀ q ∈ S, ContinuousAt L q) (k : ℝ) (hk : k ≠ 0)
    (hd : ∀ (z : ℝ → Space) t, z t ∈ S → HasDerivAt z (compact f (z t)) t →
      L (z t) = 0 → 0 < k*deriv (L ∘ z) t) : Sided S L := by
  rcases lt_or_gt_of_ne hk with hk|hk
  swap
  · exact h.cut hc (fun z t hs hz he => pos_of_mul_pos_right (hd z t hs hz he) hk.le)
  have hh : Sided S (fun q => -L q) := by
    apply h.cut (fun _ h => (hc _ h).neg)
    intro z t hs hz he
    have hd := neg_of_mul_pos_right (hd z t hs hz (neg_eq_zero.mp he)) hk.le
    have hv := (differentiableAt_of_deriv_ne_zero hd.ne).hasDerivAt.neg
    exact hv.deriv.symm ▸ neg_pos.mpr hd
  exact hh.elim (fun h => .inr (fun q hq => neg_pos.mp (h q hq)))
    (fun h => .inl (fun q hq => neg_neg_iff_pos.mp (h q hq)))

theorem no_increase (h : Ribbon f p S) (hc : ∀ q ∈ S, ContinuousAt L q)
    (hd : ∀ (z : ℝ → Space), Trajectory f z → (∀ t, z t ∈ S) →
      Monotone (L ∘ z) ∧ ¬∃ c, ∀ t, L (z t)=c) : False := by
  rcases h with ⟨z,_,hz,_,rfl⟩|⟨N,_,rfl⟩
  · obtain ⟨hm,hn⟩ := hd _ hz.toTrajectory mem_range_self
    have he (u v : ℝ) : L (z u) ≤ L (z v) := by
      obtain ⟨t,ht,he⟩ := hz.periodic.exists_mem_Ioc hz.pos v u
      rw [he]; exact hm ht.1.le
    exact hn ⟨_,fun t => le_antisymm (he t 0) (he 0 t)⟩
  have he (a b z) (e : N.Track a b z) : L a < L b := by
    obtain ⟨hm,hn⟩ := hd _ e.orbit (N.track_mem e)
    by_contra! he
    apply hn
    refine ⟨L a,fun t => le_antisymm ?_ ?_⟩
    · exact (ge_of_tendsto ((hc _ (N.knot_mem e.right)).tendsto.comp e.stop)
        ((eventually_ge_atTop t).mono (fun _ hu => hm hu))).trans he
    exact le_of_tendsto ((hc _ (N.knot_mem e.left)).tendsto.comp e.start)
      ((eventually_le_atBot t).mono (fun _ hu => hm hu))
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨b,z,hz⟩ := N.leaves ha
  exact (lt_irrefl (L a)) (N.propagate (P:=fun v => L a < L v)
    (fun _ _ _ h ht => ht.trans (he _ _ _ h)) hz.right (he _ _ _ hz) ha)

end Chambers.Wheel.Ribbon
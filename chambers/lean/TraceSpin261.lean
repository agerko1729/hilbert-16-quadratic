import Rail261
import SweepRepel261

/-! Angular motion on a compact invariant set. If a point with
the wrong turn occurs, maximize the squared ordinate among
all such points and take a short step away from the axis. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f : Coeff} {K : Set Plane} {z : ℝ → Space}

theorem Rotor.max_turn (h : Rotor f) (hc : IsCompact K) (ho : ∀ p ∈ K, localArc f K p)
    (ha : ∀ p ∈ K, spin f p ≤ 0 → p.2*(vel f p).2 ≠ 0) : ∀ p ∈ K, 0 < spin f p := by
  intro p hp
  by_contra! hs
  let A := K ∩ {q | spin f q ≤ 0}
  have hA : IsCompact A := hc.inter_right (isClosed_le (spin_cont f) continuous_const)
  have hY : Continuous (fun q : Plane => q.2^2) := continuous_snd.pow _
  obtain ⟨q,⟨hq,hh⟩,hmax⟩ := hA.exists_isMaxOn ⟨p,hp,hs⟩ hY.continuousOn
  let s := q.2*(vel f q).2
  have hv : s ≠ 0 := ha q hq hh
  have hn : q ≠ 0 := fun he => by simp [s,he] at hv
  obtain ⟨u,hu,hi,hd⟩ := step (ho q hq) s
  have hd' : HasDerivAt (fun t => (u t).2^2) (2*s^2) 0 := by
    have hr : HasDerivAt (fun t => (u t).2) (s*(vel f q).2) 0 := hd.snd
    apply (hr.pow 2).congr_deriv
    simp [hu,s];ring
  have he := steps_up hd' (congrArg (fun q : Plane => q.2^2) hu) (mul_pos two_pos (sq_pos_of_ne_zero hv))
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), spin f (u t) < 0 := by
    rcases (show spin f q ≤ 0 from hh).eq_or_lt with h₀|h₀
    swap
    · exact (((spin_cont f).continuousAt.comp hd.continuousAt).eventually_lt continuousAt_const
        (by simpa [hu] using h₀)).filter_mono nhdsWithin_le_nhds
    obtain ⟨r,hr⟩ := Equator.proportional hn h₀
    have hsr : 0 < s*r := by
      have ht : 0 < (vel f q).2^2 := sq_pos_of_ne_zero (right_ne_zero_of_mul hv)
      unfold s; rw [hr] at ht ⊢
      change 0 < (r*q.2)^2 at ht
      change 0 < q.2*(r*q.2)*r
      linarith only [ht]
    rw [hr,smul_smul] at hd
    have hspin : Differentiable ℝ (spin f) := by unfold spin vel hom wedge; fun_prop
    have he := (hspin (u 0)).hasFDerivAt.comp_hasDerivAt 0 hd
    rw [hu,h.spin_turn _ _ h₀] at he
    exact steps_down he ((congrArg (spin f) hu).trans h₀) (neg_neg_of_pos (mul_pos hsr (h.rot _ hn)))
  obtain ⟨t,ht,hs⟩ := (he.and hs).exists
  exact ht.not_ge (hmax ⟨hi t,hs.le⟩)

theorem Rotor.bounded_turn (h : Rotor f) (hf : f ∈ U) (hn : NoOrbit f) (hd : 0 < det f 0)
    (ht : 0 < tr f 0) (hz : Trajectory f z) (hw : 0 < (z 0).2) (hs : ∀ q ∈ omega z, 0 < q.2)
    (ha : ∀ p ∈ shadow z, p ≠ 0 → spin f p ≤ 0 → p.2*(vel f p).2 ≠ 0) : False := by
  obtain ⟨b,hb,hE⟩ := energy_floor ⟨h.base,hd,ht⟩ hz hw
  have hc : Continuous (Collar.energy f 0) := by unfold Collar.energy Collar.metric Collar.dot act;fun_prop
  have he := shadow_sub (isClosed_le continuous_const hc) ((eventually_ge_atTop 0).mono hE) hs
  have h₀ : (0:Plane) ∉ shadow z := by
    intro hh
    have he' := he hh
    simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at he'
    exact hb.not_ge he'
  have hK : IsCompact (shadow z) := by
    have hc : IsCompact (omega z) := disk_compact.of_isClosed_subset isClosed_setOfPred_clusterPt
      (fun _ hp => in_disk hz.solution hp)
    exact hc.image_of_continuousOn (fun p hp => (chart_cont (hs _ hp)).continuousWithinAt)
  have ht' (p : Plane) (hp : p ∈ shadow z) := ha _ hp (fun h => h₀ (h ▸ hp))
  have hv (p : Plane) (hp : p ∈ shadow z) : vel f p ≠ 0 := by
    intro he
    exact ht' p hp (by simp [spin,wedge,he]) (by simp [he])
  have hu (p : Plane) (hp : p ∈ shadow z) : localArc f (shadow z) p := by
    obtain ⟨q,hq,rfl⟩ := hp
    obtain ⟨x,hx,he,ht⟩ := travels hz.solution hq
    have hn : compact f (x 0) ≠ 0 := by
      rw [he]
      exact fun he => hv _ ⟨q,hq,rfl⟩ (finite_zero (hs q hq).ne' he).2
    exact ⟨x,hx.trajectory hn,hs _ (ht 0),congrArg affine he,fun t => ⟨_,ht t,rfl⟩⟩
  have hh : Winding f z := ⟨h,hz,hw,hs,h₀,fun p hp => (h.max_turn hK hu ht' p hp).le⟩
  obtain ⟨q,hq,hz,_⟩ := hh.stationary hf hn
  exact hv q hq hz

end Chambers.Wheel
import PivotCompare261

/-! Compactness criterion for forward affine trajectories. A weighted
height keeps them away from infinity when the stationary directions
in the closed trapping region all repel the affine plane. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Repulsion
variable {f : Coeff} {z : ℝ → Space}

def change (f : Coeff) (q : Space) :=
  (f 9+(f 11-f 4-f 9)*q.1.2^2)*(compact f q).1.2 +
  (f 5-(f 10-f 3+f 5)*q.1.1^2)*(compact f q).1.1

def rate (f : Coeff) (k : ℝ) (q : Space) := k*change f q - radial f q
def height (f : Coeff) (k : ℝ) (q : Space) := q.2*Real.exp (k*primitive f q)

theorem continuous_rate (f : Coeff) (k : ℝ) : Continuous (rate f k) := by
  unfold rate change compact radial hom
  fun_prop

theorem continuous_height (f : Coeff) (k : ℝ) : Continuous (height f k) :=
  continuous_snd.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_primitive f)))

theorem boundary {q : Space} (hq : q ∈ disk) (he : q.2 = 0) :
    change f q = (ang f q.1)^2 := by
  obtain ⟨p,w⟩ := q
  change w = 0 at he
  subst w
  have hu : p.1^2+p.2^2 = 1 := by simpa using hq.1
  have hv : ang f p =
      (f 9+(f 11-f 4-f 9)*p.2^2)*p.1-(f 5-(f 10-f 3+f 5)*p.1^2)*p.2 := by
    unfold ang hom
    linear_combination (f 9*p.1-f 5*p.2)*hu
  unfold change
  rw [boundary_vector hu]
  dsimp only
  rw [hv]
  ring

theorem flow (h : Trajectory f z) (k t : ℝ) :
    HasDerivAt (height f k ∘ z) (rate f k (z t)*height f k (z t)) t := by
  have hx := h.X t
  have hy := h.Y t
  have hp : HasDerivAt (primitive f ∘ z) (change f (z t)) t := by
    exact ((((hy.const_mul (f 9)).add ((hy.pow 3).const_mul ((f 11-f 4-f 9)/3))).add
      (hx.const_mul (f 5))).sub ((hx.pow 3).const_mul ((f 10-f 3+f 5)/3))).congr_deriv
      (by simp [change]; ring)
  exact ((h.W t).mul ((hp.const_mul k).exp)).congr_deriv (by
    simp only [Function.comp_apply,rate,height,compact]; ring)

theorem floor {S : Set Space} (hs : IsCompact S) {u : Space → ℝ} (hu : Continuous u)
    (h : ∀ q ∈ S, 0 < u q) : ∃ d > (0:ℝ), ∀ q ∈ S, d < u q := by
  by_cases he : S.Nonempty
  · obtain ⟨q,hq,hmin⟩ := hs.exists_isMinOn he hu.continuousOn
    have hv := h q hq
    exact ⟨u q/2,by linarith,fun x hx => (half_lt_self hv).trans_le (hmin hx)⟩
  exact ⟨1,zero_lt_one,fun q hq => (he ⟨q,hq⟩).elim⟩

variable {S : Set Space} (hS : IsCompact S) (hd : S ⊆ disk)
  (hb : ∀ q ∈ S, q.2 = 0 → ang f q.1 = 0 → radial f q < 0)
include hS hd hb

theorem growth : ∃ k, ∀ q ∈ S, q.2 = 0 → 0 < rate f k q := by
  have hr : Continuous (radial f) := by unfold radial hom; fun_prop
  let A := (S ∩ {q | q.2 = 0}) ∩ {q | 0 ≤ radial f q}
  have hA : IsCompact A := (hS.inter_right (isClosed_eq continuous_snd continuous_const)).inter_right
    (isClosed_le continuous_const hr)
  have hc : Continuous (fun q : Space => ang f q.1 ^ 2) := by unfold ang hom; fun_prop
  obtain ⟨d,hd',hfloor⟩ := floor hA hc fun q hq => sq_pos_of_ne_zero
    fun he => hq.2.not_gt (hb q hq.1.1 hq.1.2 he)
  obtain ⟨m,hm⟩ := (hS.image hr).bddAbove
  let k := (|m|+1) / d
  have hk : 0 < k := div_pos (by positivity) hd'
  refine ⟨k,?_⟩
  intro q hq hw
  rw [rate,boundary (hd hq) hw,sub_pos]
  rcases lt_or_ge (radial f q) 0 with h|h
  · exact h.trans_le (mul_nonneg hk.le (sq_nonneg _))
  have h₁ := hm (mem_image_of_mem _ hq)
  have h₂ := mul_lt_mul_of_pos_left (hfloor q ⟨⟨hq,hw⟩,h⟩) hk
  rw [show k*d = |m|+1 from div_mul_cancel₀ _ hd'.ne'] at h₂
  linarith only [h₁,h₂,le_abs_self m]

theorem stays (h : Trajectory f z) (hw : 0 < (z 0).2) (hs : ∀ t ≥ (0:ℝ), z t ∈ S) :
    ∀ q ∈ Limit.omega z, 0 < q.2 := by
  obtain ⟨k,hk⟩ := growth hS hd hb
  let A := S ∩ {q | rate f k q ≤ 0}
  have hA : IsCompact A := hS.inter_right (isClosed_le (continuous_rate _ _) continuous_const)
  have hp (q : Space) (hq : q ∈ A) : 0 < height f k q := by
    refine mul_pos ((hd hq.1).2.lt_of_ne (fun he => hq.2.not_gt (hk _ hq.1 he.symm))) (Real.exp_pos _)
  obtain ⟨d,hd',hj⟩ := floor hA (continuous_height _ _) hp
  let b := min d (height f k (z 0))
  have hb' : 0 < b := lt_min hd' (mul_pos hw (Real.exp_pos _))
  let u := fun t => height f k (z t) - b
  have hu (t : ℝ) : HasDerivAt u (rate f k (z t)*height f k (z t)) t := (flow h k t).sub_const _
  have hpos (t : ℝ) (ht : 0 < t) : b ≤ height f k (z t) := by
    apply sub_nonneg.mp
    apply le_of_lt
    apply FourCycles.Excursion.upcross ht (fun t _ => (hu t).differentiableAt) _
      (sub_nonneg.mpr (min_le_right _ _))
    intro x hx he
    rw [(hu x).deriv,sub_eq_zero.mp he]
    refine mul_pos ?_ hb'
    by_contra! hn
    have hi := hj _ ⟨hs x hx.1,hn⟩
    rw [sub_eq_zero.mp he] at hi
    exact hi.not_ge (min_le_left _ _)
  intro q hq
  have ht := Wheel.omega_sub (isClosed_le continuous_const (continuous_height f k))
    ((eventually_gt_atTop 0).mono hpos) hq
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp (hb'.trans_le ht)

end Chambers.Repulsion
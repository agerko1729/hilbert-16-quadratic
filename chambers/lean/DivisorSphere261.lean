import DivisorMeridian261
import DivisorForce261

/-! Flux from the pivot is a strict potential along every compactified
track, even those on the equator. This precludes recurrence. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Divisor
open Chart
open Chambers.Affine (wedge)
variable {f : Coeff} {q : Space} {s : ℝ}

theorem lower_weight (hq : q ∈ disk) (hs : s ∈ Icc (0:ℝ) 1) :
    s*R (pt q)*q.2 + (1-s) ≤ W (s • pt q) := by
  have hh := congrArg Prod.snd (coords hq).2
  change W (pt q) = R (pt q)*q.2 at hh
  have he : W (s • pt q) = s*W (pt q)+(1-s)+s*(1-s)*Affine.sq (pt q) := by
    simp [W,Affine.sq]; ring
  rw [he,hh,←mul_assoc]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (Collar.nonneg _))

theorem hw (hq : q ∈ disk) (hs : s ∈ Icc (0:ℝ) 1) : 1-s ≤ W (s • pt q) :=
  (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hs.1 (rpos _).le) hq.2)).trans (lower_weight hq hs)

theorem chart_turn (hq : q ∈ disk) (hv : wedge q.1 (compact f q).1 < 0) :
    FourCycles.wedge (pt q-0) ((2*R (pt q)^2)⁻¹ • K f (pt q)) < 0 := by
  rw [odef hq,sub_zero]
  have he : FourCycles.wedge (pt q)
      ((1+q.2)⁻¹ • (compact f q).1 - ((compact f q).2/(1+q.2)^2) • q.1) =
      ((1+q.2)⁻¹)^2 * wedge q.1 (compact f q).1 := by
    simp only [FourCycles.wedge,pt,wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub]; ring
  rw [he]
  have h := hq.2
  exact mul_neg_of_pos_of_neg (by positivity) hv

namespace Gauge
variable {N : Network f} (C : Gauge f)

theorem chart_segment (hh : C.Scale) (ho : 0 < C.U (0,1))
    (hq : q ∈ disk) (hu : ∀ w ≥ q.2, 0 < C.U (q.1,w)) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < C.U (m (s • pt q)) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · simpa [m,W,Affine.sq] using ho
  let k := s*R (pt q)
  have hk : 0 < k := mul_pos hpos (rpos _)
  let w := W (s • pt q) / k
  have he : q.2 ≤ w := by
    apply (le_div_iff₀ hk).2
    unfold k
    linarith only [lower_weight hq hs,hs.2]
  have hm : m (s • pt q) = k • (q.1,w) := by
    have h₁ := congrArg Prod.fst (coords hq).2
    change (2:ℝ) • pt q = R (pt q) • q.1 at h₁
    apply Prod.ext
    · change (2:ℝ) • s • pt q = k • q.1
      rw [smul_comm,h₁,smul_smul]
    exact (mul_div_cancel₀ _ hk.ne').symm
  rw [hm,hh _ hk]
  exact hu _ he

theorem segment_smooth (hb : C.safePower)
    (h : ∀ s ∈ Icc (0:ℝ) 1, 0 < C.U (m (s • pt q))) : Flux.smooth C.force 0 (pt q-0) := by
  intro s hs
  rw [Flux.ray,sub_zero,zero_add]
  exact C.smooth_force hb (h s hs).ne'

theorem segment_mean (hb : C.safePower) (hq : q ∈ disk) (hn : q.1 ≠ 0)
    (h : ∀ s ∈ Icc (0:ℝ) 1, 0 < C.U (m (s • pt q))) : 0 < Flux.mean C.force 0 (pt q-0) := by
  have hi : pt q ≠ 0 := smul_ne_zero (inv_ne_zero (by linarith [hq.2])) hn
  have h₁ (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      0 ≤ s*Flux.div C.force (s • pt q) ∧ (s < 1 → 0 < s*Flux.div C.force (s • pt q)) := by
    have ht := h s ⟨hs.1.le,hs.2⟩
    have hu := hw hq ⟨hs.1.le,hs.2⟩
    have he : 0 ≤ W (s • pt q) := (sub_nonneg.mpr hs.2).trans hu
    have hv := C.pos (m (s • pt q)) (smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (smul_ne_zero hs.1.ne' hi))
    have hr := rpos (s • pt q)
    have hp := hs.1
    rw [C.div_force hb he ht.ne',density]
    constructor
    · have hh := Real.rpow_nonneg he C.exponent
      positivity
    intro hh
    have hk := Real.rpow_pos_of_pos (lt_of_lt_of_le (sub_pos.mpr hh) hu) C.exponent
    positivity
  apply intervalIntegral.integral_pos zero_lt_one (C.segment_smooth hb h).div
  · intro s hs
    simpa only [Flux.ray,zero_add,sub_zero] using (h₁ s hs).1
  refine ⟨1/2,by norm_num,?_⟩
  simpa only [Flux.ray,zero_add,sub_zero] using (h₁ (1/2) (by norm_num)).2 (by norm_num)

theorem no_pivot (h : N.Pivot 0) (hs : Network.sense f 0 < 0)
    (hh : C.Scale) (ho : 0 < C.U (0,1)) (hb : C.b < 0) (hd : C.safePower)
    {v : Plane} (hv : v ≠ 0) (hr : ∀ w ≥ (0:ℝ), 0 < C.U (v,w)) : False := by
  have h₁ (q : Space) (hq : q ∈ N.support) (s) (ht : s ∈ Icc (0:ℝ) 1) :
      0 < C.U (m (s • pt q)) :=
    C.chart_segment hh ho (N.disk_mem hq) (C.meridian h hs hh ho hb hv hr _ hq) ht
  let F := fun q => -Flux.flux C.force 0 (pt q-0)
  apply N.strict_no F
  · intro q hq
    have ht := C.segment_smooth hd (h₁ q (N.knot_mem hq))
    exact (ht.cont.comp (f:=fun q => pt q-0) ((cont (N.isSaddle hq).1.2).sub continuousAt_const)).neg
  intro i j z e
  apply strictMono_of_deriv_pos
  intro t
  have hq := N.track_mem e t
  have hm := N.disk_mem hq
  have ht := C.segment_smooth hd (h₁ _ hq)
  have he := chart_turn hm (spin h hs e t)
  have hn : (z t).1 ≠ 0 := by simpa [Sense.vector] using h.vector_ne hq
  have hu := C.segment_mean hd hm hn (h₁ _ hq)
  have hv' : FourCycles.wedge ((2*R (pt (z t))^2)⁻¹ • K f (pt (z t))) (C.force (pt (z t))) = 0 := by
    simp [force,FourCycles.wedge]; ring
  have ha := (Flux.rate (ode e.orbit t) ht hv').neg
  change 0 < deriv (-fun t => Flux.flux C.force 0 ((pt ∘ z) t-0)) t
  rw [ha.deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos he hu)

end Gauge
end Chambers.Divisor

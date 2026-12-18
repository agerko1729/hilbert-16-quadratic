import AscendClockCombine261
import AscendClockMoment261

/-! At a cubic contact, compensate the unmodified
response by a boundary tilt. Its value vanishes and its
radial derivative is strictly positive. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles
open Variation (point κ b₀)
open Restoration (slice ratio)
open Motion (col Q)
variable {p : Params} {a : Base → Plane} {x : ℝ} (b : Bundle p a x)

def pivot (p : Params) (s : ℝ) : Point := pure p - (κ p*s) • shear - b₀ p • bias

namespace Bundle
variable (hD : AnalyticAt ℝ (gapD p a) (loc p x))
    (hd : deriv (slice (gapD p a ∘ chart p) 0) x=0)
    (h₂ : iteratedDeriv 2 (slice (gapD p a ∘ chart p) 0) x=0)
    (h : ChamberClock.admissible p) (hc : ChamberInterior.cap p)
    (hb : ChamberMixed.Box p) (hk : κ p<0)
include b hD hd h₂ h hc hb hk

theorem moments : ∃ M, p.q^2/p.A<M ∧
    col (gapD p a) (pivot p M) (loc p x)=0 ∧
    0<Q (gapD p a) (loc p x) rad (pivot p M) := by
  let D := gapD p a
  let V := loc p x
  let G := D ∘ chart p
  have hr : Variation.Regular b.s.maps p G (x,0) := b.s.regular
  obtain ⟨hB,_,β,w,hv⟩ := ChamberClock.regular_higher h (.inr hc) b.s hd h₂
  let M := ChamberClock.moment 1 b.s.path
  let S := ChamberClock.moment 0 b.s.path
  obtain ⟨hM,j,hj,hj'⟩ := hv 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨hS,k,_,hk'⟩ := hv 0 ⟨le_rfl,zero_le_one⟩
  have hj'' : HasDerivAt (b.phase β 1) j x := hj'
  have hk'' : HasDerivAt (b.phase β 0) k x := hk'
  have hpath := (path_D w).continuousAt.tendsto
  rw [path_zero w] at hpath
  have hm₀ : 0<b.phase β 0 x := by rw [b.phase_zero w hd];exact hS
  have hm₁ : 0<b.phase β 1 x := by rw [b.phase_zero w hd];exact hM
  have ho : 0<b.scale (point x (β x)) := by rw [w.start];exact b.scale_pos hd
  have he : (fun y => b.phase β 0 y*b.force bias (point y (β y))) =ᶠ[𝓝 x]
      (fun y => b.phase β 1 y*b.force shear (point y (β y))) := by
    filter_upwards [hpath.eventually b.r.eventually,w.roots,
      hk''.continuousAt.eventually_mem (Ioi_mem_nhds hm₀),hj''.continuousAt.eventually_mem (Ioi_mem_nhds hm₁),
      (b.scale_reg w hd h₂).continuousAt.eventually_mem (Ioi_mem_nhds ho)] with y r hz hs hm ho
    have h₀ := b.signal (u:=point y (β y)) r hz ho.ne' (.inl rfl) hs.ne'
    have h₁ := b.signal (u:=point y (β y)) r hz ho.ne' (.inr rfl) hm.ne'
    simpa [unit,phase] using h₀.trans h₁.symm
  have he' := (hk''.fun_mul (b.force_D w hd h₂ hD bias)).unique
    ((hj''.fun_mul (b.force_D w hd h₂ hD shear)).congr_of_eventuallyEq he)
  have he₀ := he.self_of_nhds
  simp only [w.start,b.force_eq hd,b.phase_zero w hd] at he₀ he'
  change S*col D bias V=M*col D shear V at he₀
  change k*col D bias V+S*Q D V rad bias=j*col D shear V+M*Q D V rad shear at he'
  have ht := (ChamberClock.copy.FourCycles.Variation.Regular.neutral hr h b.s.root hd).2
  have h₀ : b.s.maps.S p (x,0)=S := by
    rw [←ChamberClock.signal_zero]
    exact ChamberClock.signal_eq b.s.regular b.s.root
  change ratio (D ∘ chart p) x=_ at ht
  rw [h₀,ratio_eq hD.differentiableAt] at ht
  have hB' : 0<col D bias V := ((cols hD.differentiableAt).2.symm.trans_gt hB)
  have hE : 0<col D shear V := pos_of_mul_pos_right (he₀.symm.trans_gt (mul_pos hS hB')) hM.le
  have heq := (div_eq_iff hB'.ne').mp ht
  change col D (pure p) V=(b₀ p+κ p*S)*col D bias V at heq
  have hh := ChamberClock.copy.FourCycles.Variation.Regular.slope hr w h hd h₂
  rw [ChamberClock.signal_zero] at hk'
  have hval := (div_eq_iff hk.ne).mp (hh.unique hk')
  change deriv (ratio (D ∘ chart p)) x=k*κ p at hval
  rw [(pure_D hD hB'.ne').deriv] at hval
  have hQ := (div_eq_iff (pow_ne_zero 2 hB'.ne')).mp hval
  change Q D V rad (pure p)*col D bias V-col D (pure p) V*Q D V rad bias=k*κ p*col D bias V^2 at hQ
  have hp : col D (pivot p M) V=col D (pure p) V-κ p*M*col D shear V-b₀ p*col D bias V := by
    simp [col,pivot]
  have hq : Q D V rad (pivot p M)=Q D V rad (pure p)-κ p*M*Q D V rad shear-b₀ p*Q D V rad bias := by
    simp [Q,pivot]
  have hu : 0<κ p*j*col D shear V*col D bias V :=
    mul_pos (mul_pos (mul_pos_of_neg_of_neg hk hj) hE) hB'
  refine ⟨M,ChamberMixed.moment_cut hb _ (b.weight_one hd) hM,?_,?_⟩
  · change col D (pivot p M) V=0
    rw [hp,heq]
    linear_combination κ p*he₀
  change 0<Q D V rad (pivot p M)
  have hh : Q D V rad (pivot p M)*col D bias V=κ p*j*col D shear V*col D bias V := by
    rw [hq]
    linear_combination hQ + Q D V rad bias*heq + (κ p*col D bias V)*he'
  exact pos_of_mul_pos_left (hh.trans_gt hu) hB'.le

end Bundle
end Chambers.Ascend.Joint
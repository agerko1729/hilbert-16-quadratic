import WheelPlace261
import WheelSafe261

/-! Invariance of the absence of bounded angular carriers under
affine conjugacy and nonzero constant time changes. -/
open Function Filter Set
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {p u : Plane} {M : Matrix2} {K : Set Plane} {c : ℝ}

theorem Carrier.scaled (h : Carrier f K) (hc : 0<c) : Carrier (c • f) K := by
  have hp (x : Plane) : vel (c • f) x=0 ↔ vel f x=0 := by simp [vel,smul_hom,hc.ne']
  have he {z : ℝ → Space} (hz : Trajectory f z) : Trajectory (c • f) (fun t => z (c*t)) :=
    hz.clock hc.ne' (fun t => by simpa using (hasDerivAt_id' t).const_mul c)
  refine ⟨h.size,?_,?_,?_⟩
  · intro s hs hv; rw [smul_det]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hc) (h.knots _ hs ((hp _).mp hv))
  · intro s hs hv
    obtain ⟨z,hz,hw,h₀,hK⟩ := h.arc _ hs (mt (hp _).mpr hv)
    exact ⟨_,he hz,by simpa using hw,by simpa using h₀,fun t => hK (c*t)⟩
  intro L hL hk hd hs
  apply h.returns L hL (fun x hx hv => hk _ hx ((hp _).mpr hv)) _ hs
  intro z hz hw hK a b hab ha
  have hh := hd _ (he hz) (by simpa using hw) (fun t => hK (c*t)) (a/c) (b/c)
    ((div_lt_div_iff_of_pos_right hc).mpr hab)
  simp only [mul_div_cancel₀ _ hc.ne'] at hh
  exact hh ha

theorem Anchored.scale (h : Anchored f p K) (hc : c≠0) : Anchored (c • f) p K := by
  have hf : Carrier (c • f) K := by
    rcases lt_or_gt_of_ne hc with hn|hp
    · simpa using h.toCarrier.neg.scaled (neg_pos.mpr hn)
    exact h.toCarrier.scaled hp
  obtain ⟨q,hq,ha⟩ := h.hit
  exact ⟨hf,q,hq,by rw [smul_ang,ha,mul_zero]⟩

def Missing (f : Coeff) (p : Plane) := ∀ K, ¬Anchored f p K

theorem Missing.safe (h : Missing f p) : Safe f p := fun _ he _ => h _ he

theorem Missing.pull (hm : Pushes M u f g) (he : Missing g (place M u p)) : Missing f p :=
  fun _ h => he _ (h.push hm)

theorem missing_push (h : Pushes M u f g) : Missing f 0 ↔ Missing g u := by
  constructor
  · intro hf
    apply Missing.pull h.inverse
    simpa [place] using hf
  intro hg
  apply Missing.pull h
  simpa [place,act_zero] using hg

theorem missing_scale (hc : c≠0) : Missing f p ↔ Missing (c • f) p := by
  constructor
  · intro hf K h
    apply hf K
    simpa [hc] using h.scale (inv_ne_zero hc)
  exact fun hf _ h => hf _ (h.scale hc)

theorem weak_rotor (hv : vel f 0=0) (ht : tr f 0=0) (hd : 0<det f 0) (ha : 0<f 7) : Rotor f := by
  refine ⟨hv,fun p hp => ?_⟩
  have he : f 8 = -f 1 := by simp [tr] at ht; linarith
  have hs : f 7*initial f p=(f 7*p.1-f 1*p.2)^2+det f 0*p.2^2 := by
    simp [initial,det,jac,act,wedge,he];ring
  apply pos_of_mul_pos_right _ ha.le
  rw [hs]
  by_cases hy : p.2=0
  · have hx : p.1≠0 := fun h => hp (Prod.ext h hy)
    rw [hy];simp;positivity
  positivity

end Chambers.Wheel

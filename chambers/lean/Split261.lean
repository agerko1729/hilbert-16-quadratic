import Successive261

/-! Realization of several hyperbolic cycles with no other periodic
images. The local sharp upper bound and the global compactness
theorem both apply at the unperturbed weak focus. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (LyapOrder ZeroTrace freq)
open FourCycles.Focus.General (D4 D6 D8 F4 F6 F8 mode order)
open FourCycles.Confinement.Hopf (localNest)
open Chambers.Affine
variable {f : Coeff} {p : Plane} {s : ℝ} {n : ℕ}

theorem Clean.splitting (hc : Clean f p) (h : Steps s (n+1) (f,p)) :
    ∃ᶠ w in 𝓝 (f,p), Steps s 0 w ∧ w.1 ∈ U ∧ sizes w.1 w.2 = (↑(n+1),↑(n+1)) := by
  have h' := h
  obtain ⟨hz,ht,P,_,_⟩ := h'
  obtain ⟨R,hR,hup⟩ := upper P ht hz
  have hh := (good_infinity_persists hc.infinite).and
    (Limit.simple_no_circuit hc.simple hc.infinite hc.nocircuit)
  have tall := (hup.and (hc.capture hR)).and
    (hc.near_finite.and ((continuous_fst.tendsto (f,p)).eventually hh))
  refine ((h.splitting hR).and_eventually tall).mono ?_
  rintro w ⟨⟨he,hlo⟩,⟨hu,hcap⟩,hfinite,hinf,hci⟩
  have ha : (small w.1 w.2 R).encard ≤ (↑(n+1):ℕ∞) := by
    simpa only [show 2*(n+1)/2 = n+1 by omega] using hu he.1
  have hs : localNest (field w.1) w.2 R ⊆ small w.1 w.2 R :=
    fun _ h => ⟨h.1.1.1.1,h.2⟩
  have hsubs := (Set.finite_of_encard_le_coe ha).eq_of_subset_of_encard_le' hs (ha.trans hlo)
  have hors (G) (hp : (field w.1).PeriodicOrbit G) : G ∈ (field w.1).hyperbolicNest w.2 :=
    (hsubs.symm.subset (hcap _ hp)).1
  have hm : w.1 ∈ U := by
    apply (regular_iff _).mpr
    rintro (h|h|h|h)
    · exact hfinite he.1 (left_ne_zero_of_mul he.2.ne') h
    · exact hinf h
    · exact Capture.nonneutral_of_hyperbolic (fun _ h => (hors _ h).2) h
    · exact hci h
  have hk : (field w.1).cycles.encard ≤ (↑(n+1):ℕ∞) :=
    (encard_mono (show (field w.1).cycles ⊆ small w.1 w.2 R from fun _ h => hcap _ h.1)).trans ha
  have hl : (↑(n+1):ℕ∞) ≤ ((field w.1).nest w.2).encard :=
    hlo.trans (encard_mono (fun _ h => h.1.1))
  have hp : ((field w.1).nest w.2).encard ≤ (field w.1).cycles.encard :=
    encard_mono (fun _ h => h.1)
  exact ⟨he,hm,Prod.ext (le_antisymm hk (hl.trans hp)) (le_antisymm (hp.trans hk) hl)⟩

theorem Clean.higher_row (hc : Clean f p) (h : Steps 1 (n+1) (f,p))
    (ha : 0 < (jac f p).2.1) (hs : sigma f = s) :
    ∃ y : sourceFields s equalCounts, Hopf.row y = (lifted f,↑(n+1),↑(n+1)) := by
  have hax : Continuous (fun w : Mark => (jac w.1 w.2).2.1) := by unfold jac; fun_prop
  have hm := hc.profile.and (hax.continuousAt.eventually_const_lt ha)
  obtain ⟨w,⟨hw,hu,he⟩,hp,hcw⟩ := ((hc.splitting h).and_eventually hm).exists
  have ht : 0 < tr w.1 w.2 := by simpa only [mul_one] using hw.2
  have hpr := hp hw.1 ht
  have hang : angularTag w.1 = angularTag f := congrArg Prod.fst hpr
  have hs' : sigma w.1 = s := by rw [sigma,hang]; exact hs
  have ho := occupied_iff.2 (show (sizes w.1 w.2).2 ≠ 0 by rw [he]; simp)
  have hh := CW.of_focus (occupied_focus ho).2 hcw
  obtain ⟨y,hy⟩ := center_row hu ho ht hh hs' (show equalCounts (sizes w.1 w.2) by rw [he]; rfl)
  exact ⟨y,hy.trans (Prod.ext hpr he)⟩

theorem steps_trace (hz : vel f p = 0) (ht : tr f p = 0) (hn : s ≠ 0) :
    ∃ᶠ w in 𝓝 (f,p), Steps s 0 w := by
  have hf : Tendsto (fun t => (detune f p (t*s),p)) (𝓝[>] (0:ℝ)) (𝓝 (f,p)) := by
    have ha : Continuous (fun t : ℝ => (detune f p (t*s),p)) :=
      ((detune_cont f p).comp (continuous_id.mul continuous_const)).prodMk continuous_const
    simpa [detune_start] using (ha.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  intro hh
  obtain ⟨t,hbad,hpos⟩ := ((hf.eventually hh).and self_mem_nhdsWithin).exists
  apply hbad
  refine ⟨(detune_zero _ _ _).trans hz,?_⟩
  change 0 < tr (detune f p (t*s)) p * s
  rw [detune_tr,ht,zero_add,mul_assoc]
  exact mul_pos hpos (mul_self_pos.mpr hn)

theorem steps_one (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hc : first f p * s < 0) : Steps s 1 (f,p) := by
  have h := zeroTrace ht hd
  have hw := h.wpos
  let A := mode (field f) p
  have hn : D4 A ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hc.ne)
  let P : LyapOrder (field f) p 2 := order h (F4 A) hn
  refine ⟨hz,h,P,?_,steps_trace hz ht (right_ne_zero_of_mul hc.ne)⟩
  have hk : 0 < freq (field f) p / freq (field f) p ^ 2 / 8 := by positivity
  change 0 < freq (field f) p / freq (field f) p ^ 2 * D4 A * (-s)
  have hp := mul_pos hk (neg_pos.2 hc)
  unfold first at hp
  convert hp using 1; ring

theorem steps_two (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hc : first f p = 0) (hq : 0 < second f p * s)
    (ha : ∃ᶠ w in 𝓝 (f,p), Steps s 1 w) : Steps s 2 (f,p) := by
  have h := zeroTrace ht hd
  have hw := h.wpos
  have h₁ : D4 (mode (field f) p) = 0 := by simpa [first] using hc
  let P : LyapOrder (field f) p 4 := order h (F6 _ h₁) (left_ne_zero_of_mul hq.ne')
  refine ⟨hz,h,P,?_,ha⟩
  change 0 < freq (field f) p / freq (field f) p ^ 4 * second f p * (-(-s))
  rw [neg_neg,mul_assoc]
  exact mul_pos (by positivity) hq

theorem steps_three (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hc : first f p = 0) (hq : second f p = 0) (he : third f p * s < 0)
    (ha : ∃ᶠ w in 𝓝 (f,p), Steps s 2 w) : Steps s 3 (f,p) := by
  have h := zeroTrace ht hd
  have hw := h.wpos
  have h₁ : D4 (mode (field f) p) = 0 := by simpa [first] using hc
  let P : LyapOrder (field f) p 6 := order h (F8 _ h₁ hq) (left_ne_zero_of_mul he.ne)
  refine ⟨hz,h,P,?_,ha⟩
  change 0 < freq (field f) p / freq (field f) p ^ 6 * third f p * (-(-(-s)))
  rw [neg_neg,mul_assoc,mul_neg]
  exact mul_pos (by positivity) (neg_pos.2 he)

end Chambers.Hopf

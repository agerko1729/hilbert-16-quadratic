import HopfVacant261
import OscillatorOrder261
import Retain261
import Secant261

/-! The local first-order Hopf alternative for quadratic fields.
The neighboring equilibrium may move. The conclusion concerns
all periodic images lying in one fixed ball, and the unique
orbit on the active side is hyperbolic and shrinks to the mark. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (LyapOrder ZeroTrace freq)
open FourCycles.Focus.General (D4 D6 D8 F4 F6 F8 mode order)
variable {f : Coeff} {p : Plane} {d : ℝ}

def small (f : Coeff) (p : Plane) (R : ℝ) := FourCycles.Confinement.Hopf.small (field f) p R

def Local (f : Coeff) (p : Plane) (d : ℝ) : Prop :=
  ∃ R > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ w : Coeff × Plane in 𝓝 (f,p), vel w.1 w.2 = 0 →
    (0 < tr w.1 w.2*d → small w.1 w.2 R = ∅) ∧
    (tr w.1 w.2*d < 0 → ∃ G ∈ (field w.1).hyperbolicNest w.2,
      G ⊆ Metric.ball w.2 ε ∧ small w.1 w.2 R = {G})

theorem params : Continuous (fun w : Coeff × Plane =>
    (FourCycles.Flow.coefficients (field w.1),w.2)) :=
  (Affine.physical_params.comp continuous_fst).prodMk continuous_snd

theorem small_mono (f : Coeff) (p : Plane) : Monotone (small f p) :=
  fun _ _ h _ hg => ⟨hg.1,hg.2.trans (Metric.ball_subset_ball h)⟩

theorem upper {n : ℕ} (P : LyapOrder (field f) p n) (h : ZeroTrace (field f) p)
    (hz : vel f p = 0) :
    ∃ R > (0:ℝ), ∀ᶠ w : Coeff × Plane in 𝓝 (f,p), vel w.1 w.2 = 0 →
      (small w.1 w.2 R).encard ≤ (n/2:ℕ) := by
  obtain ⟨R,hR,hh⟩ := FourCycles.Confinement.Hopf.count P h ((field_eval _ _).trans hz)
  refine ⟨R,hR,?_⟩
  filter_upwards [(params.tendsto (f,p)).eventually hh] with w hw he
  exact hw ((field_eval _ _).trans he)

theorem of_order (P : LyapOrder (field f) p 2) (h : ZeroTrace (field f) p) (hz : vel f p = 0)
    {k : ℝ} (hk : 0 < k) (he : P.c = k*d) : Local f p d := by
  have hz' := (field_eval _ _).trans hz
  obtain ⟨r,hr,hn⟩ := upper P h hz
  obtain ⟨s,hs,hvac⟩ := FourCycles.Confinement.Hopf.vacant P h hz'
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  refine ⟨R,hR,fun ε hε => ?_⟩
  have hb := FourCycles.Confinement.Hopf.birth P h hz' (lt_min hR hε)
  filter_upwards [hn,(params.tendsto (f,p)).eventually (hvac.and hb)] with w hn hh hz
  have htw : (field w.1).trace w.2 * P.c = k * (tr w.1 w.2*d) := by
    rw [he,field_trace]; ring
  have heq := (field_eval _ _).trans hz
  constructor
  · intro hp
    have ht : small w.1 w.2 s = ∅ := hh.1 heq (htw.symm ▸ mul_pos hk hp)
    exact Set.subset_empty_iff.mp (ht ▸ small_mono w.1 w.2 (min_le_right r s))
  intro hp
  obtain ⟨G,hG,hsub⟩ := hh.2 heq (htw.symm ▸ mul_neg_of_pos_of_neg hk hp)
  have hi : G ∈ small w.1 w.2 R := ⟨hG.1.1.1,hsub.trans (Metric.ball_subset_ball (min_le_left _ _))⟩
  have hle : (small w.1 w.2 R).encard ≤ 1 :=
    (Set.encard_mono (small_mono _ _ (min_le_left r s))).trans (hn hz)
  refine ⟨G,hG,hsub.trans (Metric.ball_subset_ball (min_le_right _ _)),?_⟩
  rcases Set.encard_le_one_iff_eq.mp hle with he|⟨Z,he⟩
  · rw [he] at hi; exact hi.elim
  rw [he] at hi
  rw [he,Set.mem_singleton_iff.mp hi]

def first (f : Coeff) (p : Plane) := 8 * D4 (mode (field f) p)
def second (f : Coeff) (p : Plane) := D6 (mode (field f) p)
def third (f : Coeff) (p : Plane) := D8 (mode (field f) p)

theorem zeroTrace (ht : tr f p = 0) (hd : 0 < det f p) : ZeroTrace (field f) p :=
  ⟨(field_trace _ _).trans ht,(field_det _ _).symm ▸ hd⟩

theorem cubic (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hn : first f p ≠ 0) : Local f p (first f p) := by
  have h := zeroTrace ht hd
  let A := mode (field f) p
  have hn' : D4 A ≠ 0 := right_ne_zero_of_mul hn
  let P : LyapOrder (field f) p 2 := order h (F4 A) hn'
  have hw := h.wpos
  apply of_order P h hz (show 0 < freq (field f) p / freq (field f) p ^ 2 / 8 by positivity)
  change freq (field f) p / freq (field f) p ^ 2 * D4 A = _ * (8 * D4 A)
  ring

theorem quintic_bound (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hc : first f p = 0) (hn : second f p ≠ 0) :
    ∃ R > (0:ℝ), ∀ᶠ w : Coeff × Plane in 𝓝 (f,p), vel w.1 w.2 = 0 →
      (small w.1 w.2 R).encard ≤ 2 := by
  have h := zeroTrace ht hd
  have h₁ : D4 (mode (field f) p) = 0 := by simpa [first] using hc
  exact upper (order h (F6 _ h₁) hn) h hz

theorem septic_bound (hz : vel f p = 0) (ht : tr f p = 0) (hd : 0 < det f p)
    (hc : first f p = 0) (hq : second f p = 0) (hn : third f p ≠ 0) :
    ∃ R > (0:ℝ), ∀ᶠ w : Coeff × Plane in 𝓝 (f,p), vel w.1 w.2 = 0 →
      (small w.1 w.2 R).encard ≤ 3 := by
  have h := zeroTrace ht hd
  have h₁ : D4 (mode (field f) p) = 0 := by simpa [first] using hc
  exact upper (order h (F8 _ h₁ hq) hn) h hz


theorem secant_mode (a b c μ : ℝ) : mode (field (Double.secant a b c μ)) 0 =
    ⟨0,a,b,-1,μ,-c⟩ := by
  let F := field (Double.secant a b c μ)
  have h : freq F 0 = 1 := by simp [freq,F,field_det,(Double.origin a b c μ).2.2]
  have hr : FourCycles.Focus.General.R F 0 = 0 := by
    simp [FourCycles.Focus.General.R,F,field,Double.secant,FourCycles.Poly.dx]
  have hk : FourCycles.Focus.General.K F 0 = -1 := by
    rw [FourCycles.Focus.General.K,h]
    simp [F,field,Double.secant,FourCycles.Poly.dx]
  change mode F 0 = _
  unfold mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,
    FourCycles.Focus.General.frame,hr,hk]
  simp [FourCycles.Focus.General.original,F,field,Double.secant]
  ring

theorem secant_first (a b c μ : ℝ) :
    first (Double.secant a b c μ) 0 = μ*(1+c) + b*(a-2*c) := by
  rw [first,secant_mode,FourCycles.Focus.General.D4_formula]
  dsimp only
  ring

theorem secant {a b c μ : ℝ} (hn : μ*(1+c) + b*(a-2*c) ≠ 0) :
    Local (Double.secant a b c μ) 0 (μ*(1+c) + b*(a-2*c)) := by
  obtain ⟨hz,ht,hd⟩ := Double.origin a b c μ
  rw [←secant_first] at hn ⊢
  exact cubic hz ht (hd.symm ▸ zero_lt_one) hn

end Chambers.Hopf

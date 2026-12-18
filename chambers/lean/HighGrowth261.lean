import HighCandidate261
import ReciprocalScale261

/-! Candidate exclusion using a scalar function which is constant
on the equator and increasing, with a strict rise on every
nonconstant trajectory in the open hemisphere. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart.Pair
open Chambers.Affine Wheel
variable {f : Coeff} {p : Plane} {K : Set Plane} {S : Set Space}

theorem Candidate.growth (h : Candidate f p K S) (hf : Rect f) (hk : 1 < f 3)
    (ha : f 6 ≠ 0) (hp : ∀ q, vel f q = 0 → 0 ≤ det f q) {G : Space → ℝ} {b : ℝ}
    (he : ∀ q ∈ S, q.2 = 0 → ContinuousAt G q ∧ G q = b)
    (hd : ∀ z, Trajectory f z → (∀ t, z t ∈ S) → (∀ t, 0 < (z t).2) →
      Monotone (G ∘ z) ∧ ¬ ∃ v, ∀ t, G (z t) = v) : False := by
  rcases h.witness with ⟨z,T,hz,_,rfl⟩|⟨N,hN,rfl⟩
  · obtain ⟨hm,hn⟩ := hd _ hz.toTrajectory (fun t => mem_range_self t) hz.interior
    have hi (s t : ℝ) : G (z s) ≤ G (z t) := by
      obtain ⟨d,ht,he⟩ := hz.periodic.exists_mem_Ioc hz.pos t s
      rw [he];exact hm ht.1.le
    exact hn ⟨_,fun t => le_antisymm (hi t 0) (hi 0 t)⟩
  have hu (v : Space) (hv : v ∈ N.knots) : v.2 = 0 := by
    have hy := N.isSaddle hv
    rcases hy.2.2 with ⟨hw,ht⟩|⟨hw,_⟩
    · exact (ht.not_ge (hp _ (finite_zero hw.ne' hy.2.1).2)).elim
    exact hw
  obtain ⟨q,hq,hw,_⟩ := Gain.meets hN (Gain.sided hf ha hk)
  rcases hq with hq|⟨i,j,z,e,t,rfl⟩
  · exact hw.ne' (hu _ hq)
  obtain ⟨hm,hn⟩ := hd _ e.orbit (N.track_mem e) (e.orbit.height_pos hw)
  have ht {v : Filter ℝ} {p : Space} (hp : p ∈ N.knots) (hz : Tendsto z v (𝓝 p)) :
      Tendsto (G ∘ z) v (𝓝 b) := by
    obtain ⟨hc,hh⟩ := he _ (N.knot_mem hp) (hu _ hp)
    exact hh ▸ hc.tendsto.comp hz
  exact hn ⟨_,fun s => le_antisymm
    (ge_of_tendsto (ht e.right e.stop) ((eventually_ge_atTop s).mono fun _ h => hm h))
    (le_of_tendsto (ht e.left e.start) ((eventually_le_atBot s).mono fun _ h => hm h))⟩

open Gain in
theorem Candidate.scale (h : Candidate f p K S) (hf : Rect f) (hk : 1 < f 3)
    (ha : f 6 ≠ 0) (hp : ∀ q, vel f q = 0 → 0 ≤ det f q) (a : Gain.Scale)
    (hpos : ∀ q ∈ S, 0 < q.1.2) (ht : ∀ q ∈ S, 0 < q.2 → 0 < a.sufficient f q) : False := by
  apply h.growth hf hk ha hp (b:= -1) (G:=a.energy f)
    (fun q hq he => ⟨a.smooth hk (hpos _ hq).ne',a.boundary hk he⟩)
  intro z h hs hw
  let G := a.energy f ∘ z
  let B := fun t => (z t).1.2*a.c (Z (z t))*Real.exp (a.exponent f (z t))*a.sufficient f (z t)
  have hn (t : ℝ) := (hpos _ (hs t)).ne'
  have hp (t : ℝ) : 0 < B t := mul_pos (mul_pos (mul_pos (hpos _ (hs t)) (a.pos _)) (Real.exp_pos _))
    (ht _ (hs t) (hw t))
  have hd (t) : HasDerivAt G (B t * W f (z t)^2) t := a.rate hf hk h (hn t) (hw t).ne'
  refine ⟨monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv.symm ▸ mul_nonneg (hp t).le (sq_nonneg _)),?_⟩
  rintro ⟨v,hv⟩
  have hx (t) : X f (z t) = 0 := by
    have hh := (hd t).deriv
    rw [show G = fun _ => v from funext hv,deriv_const] at hh
    have hr : W f (z t) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hh.symm).resolve_left (hp t).ne')
    have hu : 0 < H f (Z (z t)) :=
      Real.rpow_pos_of_pos (sq_pos_of_ne_zero (div_ne_zero (hw t).ne' (hn t))) _
    exact (mul_eq_zero.mp hr).resolve_left hu.ne'
  have hr := (rate_X hf h (hn 0)).deriv
  rw [show X f ∘ z = fun _ => 0 from funext hx,deriv_const,hx 0] at hr
  have he : Gain.R f (Z (z 0)) = 0 := by
    have := (mul_eq_zero.mp hr.symm).resolve_left (hn 0)
    linarith only [this]
  exact h.moving 0 (Gain.zero hf (hn 0) (hx 0) he)

end Chambers.Chart.Pair

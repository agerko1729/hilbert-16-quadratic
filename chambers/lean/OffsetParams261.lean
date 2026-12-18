/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.DoubleProfiles
/-! The partial fractions and height derivatives for a negative
second damping zero. Adapted from FourCycles/DoubleProfiles. -/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.DoubleParams
variable (p : DoubleParams)
def opposite : Prop :=
  p.K < 0 ∧ p.q ≠ 0 ∧ p.q ≠ 1 ∧ p.q ≠ -1 ∧ 1 + 2*p.q ≠ 0

theorem damping_eq_offset (hp : p.opposite) {y : ℝ} (hy : y ≠ 0) :
    p.chart.damping y = -p.A y / y := by
  have h := hp.2.2.2.2
  dsimp [Perko.Chart.damping, chart, A]
  field_simp
  ring

theorem gamma_lt_offset (hp : p.opposite) : p.γ < 1 / 4 := by
  rw [γ, div_lt_iff₀ (sq_pos_of_ne_zero hp.2.2.2.2)]
  nlinarith

theorem N_eq_offset (hp : p.opposite) {y : ℝ} (hy : y ≠ 0) (h₁ : y ≠ 1) (h₂ : y ≠ p.K) :
    p.N y = p.C - (1 + p.q) * (1 + p.K) / ((1 + 2 * p.q) ^ 2 * y) +
      p.q * p.K / ((1 + 2 * p.q) ^ 2 * y ^ 2) - p.U / (y - 1) - p.V / (y - p.K) := by
  have hr := hp.1
  have hn : p.K ≠ 0 := hr.ne
  have hkr : p.K - 1 ≠ 0 := by linarith
  have ht := hp.2.2.2.2
  rw [N, A, U, V, p.R_eq hy, p.R_eq one_ne_zero, p.R_eq (by linarith : p.K ≠ 0)]
  dsimp only [chart]
  field_simp
  ring

theorem D_eq_offset (hp : p.opposite) {y : ℝ} (hy : y ≠ 0) (h₁ : y ≠ 1) (h₂ : y ≠ p.K) :
    p.D y = -p.γ * p.F y + p.S y * (p.L / p.k - p.U / (y - 1) - p.V / (y - p.K)) := by
  have hr := hp.1
  have hq := hp.2.1
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  have hu : 1 + p.q ≠ 0 := by intro e; apply hp.2.2.2.1; linarith
  have hv := hp.2.2.2.2
  rw [D, p.N_eq_offset hp hy h₁ h₂, F, γ, L]
  field_simp
  unfold k
  ring

theorem F_deriv_offset (hp : p.opposite) {y : ℝ} (hy : 0 < y) : HasDerivAt p.F (p.Fd y) y := by
  have hq := hp.2.1
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  have hu : 1 + p.q ≠ 0 := by intro e; apply hp.2.2.2.1; linarith
  have h := hasDerivAt_id' y
  have h₁ := (hasDerivAt_const y (1 + p.K)).div (h.const_mul p.q) (by positivity)
  have h₂ := (hasDerivAt_const y p.K).div ((h.pow 2).const_mul (1 + p.q)) (by dsimp; positivity)
  convert! (p.S_deriv hy).mul ((h₁.const_add (1 / p.k)).sub h₂) using 1
  dsimp [Fd, A]
  field_simp
  unfold k
  ring

theorem D_deriv_offset (hp : p.opposite) {y : ℝ} (hy : 0 < y) (h₁ : y ≠ 1) (h₂ : y ≠ p.K) :
    HasDerivAt p.D (-(p.slope y * p.Fd y)) y := by
  have he : p.D =ᶠ[𝓝 y] (fun x =>
      -p.γ * p.F x + p.S x * (p.L / p.k - p.U / (x - 1) - p.V / (x - p.K))) := by
    filter_upwards [eventually_ne_nhds hy.ne', eventually_ne_nhds h₁, eventually_ne_nhds h₂]
      with x hx h1 h2
    exact p.D_eq_offset hp hx h1 h2
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  have h := hasDerivAt_id' y
  have hu := (hasDerivAt_const y p.U).div (h.sub_const 1) (sub_ne_zero.mpr h₁)
  have hv := (hasDerivAt_const y p.V).div (h.sub_const p.K) (sub_ne_zero.mpr h₂)
  have hd := ((p.F_deriv_offset hp hy).const_mul (-p.γ)).add
    ((p.S_deriv hy).mul ((hu.const_sub (p.L / p.k)).sub hv))
  convert! hd.congr_of_eventuallyEq he using 1
  dsimp [slope, Fd, A, B, b]
  field_simp
  unfold k
  ring


end FourCycles.DoubleParams

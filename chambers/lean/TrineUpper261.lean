import TrineFloor261

/-! A Lyapunov certificate for the upper sector, valid all
the way up to the finite saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Good
open Chambers.Affine Chart Wheel
variable {w : Data} (h : w.Good) {S : Set Space} {z : ℝ → Space}
include h

theorem award : ∃ c > (0:ℝ), ∀ x ≥ w.B, 0 < Gain.test w.f c x := by
  let l := 2*w.k+1
  have hl : 0 < l := by unfold l; linarith only [h.k]
  have hh : 0 ≤ Gain.m w.f := by unfold Gain.m; rw [h.k_id];linarith only [h.k]
  have hb : 0 < l*w.B+w.N := by
    unfold l N
    have he : 0 < w.A+w.v+w.B-w.C := by linarith only [h.posA,h.v,h.hB]
    linarith only [mul_pos h.posK he,h.posA,h.posB]
  let j := (l*w.A+w.N)/(w.A-w.B)
  have hj : l < j := (lt_div_iff₀ (sub_pos.mpr h.hA)).mpr (by linarith only [hb])
  have hj' : j*(w.A-w.B) = l*w.A+w.N := div_mul_cancel₀ _ (sub_ne_zero.mpr h.hA.ne')
  let E := fun x : ℝ => w.k*Gain.H w.f x*(x-w.C)*(x+w.v)
  have he (x : ℝ) (hx : w.B ≤ x) : 0 < E x := by
    have hv := h.posB.trans_le hx
    exact mul_pos (mul_pos (mul_pos h.posK (Real.rpow_pos_of_pos (sq_pos_of_pos hv) _))
      (sub_pos.mpr (h.hB.trans_le hx))) (add_pos hv h.v)
  have hE (x y : ℝ) (hx : w.B ≤ x) (hy : x ≤ y) : E x ≤ E y := by
    have h1 := h.posB.trans_le hx
    have h2 := h.hB.trans_le hx
    have hk := h.posK
    have hv := h.v
    have h3 : 0 ≤ Gain.H w.f y := Real.rpow_nonneg (sq_nonneg _) _
    have h4 : Gain.H w.f x ≤ Gain.H w.f y :=
      Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ h1.le hy 2) hh
    have h5 := h2.trans_le hy
    unfold E;gcongr
  let c := j/E w.A
  have hc : 0 < c := div_pos (hl.trans hj) (he _ h.hA.le)
  have hc' : c*E w.A=j := div_mul_cancel₀ _ (he _ h.hA.le).ne'
  refine ⟨c,hc,?_⟩
  intro x hx
  have hd : 0 ≤ (x-w.A)*(E x-E w.A) := by
    rcases le_total w.A x with he|he
    · exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (hE _ _ h.hA.le he))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he) (sub_nonpos.mpr (hE _ _ hx he))
  have ht : Gain.test w.f c x = w.d + (j-l)*(x-w.A)^2 + c*(x-w.B)*((x-w.A)*(E x-E w.A)) := by
    rw [Gain.test,h.T₁,h.R₁]
    unfold U₁
    unfold l at hj' ⊢
    unfold E at hc' ⊢
    linear_combination (x-w.A)*hj'+(x-w.A)*(x-w.B)*hc'
  rw [ht]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h.d (mul_nonneg (sub_nonneg.mpr hj.le) (sq_nonneg _)))
    (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hx)) hd)

theorem moves (hz : Trajectory w.f z) (hy : ∀ t, (z t).1.2 ≠ 0) : ∃ t, Gain.X w.f (z t) ≠ 0 := by
  by_contra! he
  have hr := (Gain.rate_X h.chart.1 hz (hy 0)).deriv
  rw [show Gain.X w.f ∘ z = fun _ => 0 from funext he,deriv_const,he 0] at hr
  have hv : Gain.R w.f (Gain.Z (z 0)) = 0 := by
    have := (mul_eq_zero.mp hr.symm).resolve_left (hy 0)
    linarith only [this]
  exact hz.moving 0 (Gain.zero h.chart.1 (hy 0) (he 0) hv)

theorem no_upper (hS : Ribbon w.f w.p S) : False := by
  obtain ⟨c,hc,ht⟩ := h.award
  have hk : 1 < w.f 3 := h.k_id.symm ▸ h.k
  apply hS.no_increase (L:=Gain.gain w.f c)
    (fun q hq => Gain.cont c hk (h.rot₁ hS hq).ne')
  intro z hz hs
  have hy (t : ℝ) := h.rot₁ hS (hs t)
  have h₁ (t : ℝ) := h.floor hS (hs t)
  have hw (t : ℝ) : 0 < (z t).2 := (div_pos_iff_of_pos_right (hy t)).mp (h.posB.trans_le (h₁ t))
  have hd (t : ℝ) := Gain.rate c h.chart.1 hk hz (hy t).ne' (hw t).ne'
  have hp (t : ℝ) : 0 < (z t).1.2*c^2 * Real.exp (Gain.E w.f c (z t)) * Gain.test w.f c (Gain.Z (z t)) :=
    mul_pos (mul_pos (mul_pos (hy t) (sq_pos_of_pos hc)) (Real.exp_pos _)) (ht _ (h₁ t))
  refine ⟨monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv.symm ▸ mul_nonneg (hp t).le (sq_nonneg _)),?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨t,ht⟩ := h.moves hz (fun t => (hy t).ne')
  have he := (hd t).deriv
  rw [show Gain.gain w.f c ∘ z = fun _ => v from funext hv,deriv_const] at he
  have hr : 0 < Gain.H w.f (Gain.Z (z t)) :=
    Real.rpow_pos_of_pos (sq_pos_of_pos (h.posB.trans_le (h₁ t))) _
  exact (mul_pos (hp t) (sq_pos_of_ne_zero (mul_ne_zero hr.ne' ht))).ne he

theorem reject (hh : ∀ S, ¬Ribbon w.f w.r S) : w.f ∈ U ∧ NoOrbit w.f := by
  apply no_ribbon h.finite h.chart.infty.1 h.chart.infty.2
  intro p S hS
  rcases h.focus hS.zero hS.focus with rfl|rfl
  · exact h.no_upper hS
  exact hh S hS

end Chambers.Trine.Data.Good
import SkiesFloor261

/-! A single gain inequality with a strict quadratic remainder
at a zero-trace extreme. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Chart Wheel
variable {w : Data} (h : w.Roots)

private theorem algebra {k A B C v l N : ℝ}
    (hPK : 0 < k) (hPA : 0 < A) (hA : B < A) (hB : C < B) (hV : 0 < v)
    (hl : 0 < l) (hb : 0 < l*B+N) (hh : 0 ≤ Gain.m w.f) :
    ∃ c > (0:ℝ), ∃ u > (0:ℝ), ∀ x ≥ B, 0 < x →
      u*(x-A)^2 ≤ (A-x)*(l*x+N) + c*Gain.H w.f x*k*(x-A)*(x-B)*(x-C)*(x+v) := by
  let j := (l*A+N)/(A-B)
  have hj : l < j := (lt_div_iff₀ (sub_pos.mpr hA)).mpr (by linarith only [hb])
  have hj' : j*(A-B) = l*A+N := div_mul_cancel₀ _ (sub_ne_zero.mpr hA.ne')
  let E := fun x : ℝ => k*Gain.H w.f x*(x-C)*(x+v)
  have he (x : ℝ) (hx : B ≤ x) (hx₀ : 0 < x) : 0 < E x := by
    have hv := hx₀
    exact mul_pos (mul_pos (mul_pos hPK (Real.rpow_pos_of_pos (sq_pos_of_pos hv) _))
      (sub_pos.mpr (hB.trans_le hx))) (add_pos hv hV)
  have hE (x y : ℝ) (hx : B ≤ x) (hx₀ : 0 < x) (hy : x ≤ y) : E x ≤ E y := by
    have h1 := hx₀
    have h2 := hB.trans_le hx
    have hk := hPK
    have hv := hV
    have h3 : 0 ≤ Gain.H w.f y := Real.rpow_nonneg (sq_nonneg _) _
    have h4 : Gain.H w.f x ≤ Gain.H w.f y :=
      Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ h1.le hy 2) hh
    have h5 := h2.trans_le hy
    unfold E;gcongr
  let c := j/E A
  have hc : 0 < c := div_pos (hl.trans hj) (he _ hA.le hPA)
  have hc' : c*E A=j := div_mul_cancel₀ _ (he _ hA.le hPA).ne'
  refine ⟨c,hc,j-l,sub_pos.mpr hj,?_⟩
  intro x hx hx₀
  have hd : 0 ≤ (x-A)*(E x-E A) := by
    rcases le_total A x with he|he
    · exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (hE _ _ hA.le hPA he))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he) (sub_nonpos.mpr (hE _ _ hx hx₀ he))
  have ht : (A-x)*(l*x+N) + c*Gain.H w.f x*k*(x-A)*(x-B)*(x-C)*(x+v) =
      (j-l)*(x-A)^2+c*(x-B)*((x-A)*(E x-E A)) := by
    unfold E at hc' ⊢
    linear_combination (x-A)*hj'+(x-A)*(x-B)*hc'
  rw [ht]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hx)) hd)

include h
theorem award₁ : ∃ c > (0:ℝ), ∃ u > (0:ℝ), ∀ x ≥ w.B,
    w.d + u*(x-w.A)^2 ≤ Gain.test w.f c x := by
  let l := 2*w.k+1
  have hl : 0 < l := by unfold l; linarith only [h.k]
  have hh : 0 ≤ Gain.m w.f := by unfold Gain.m; rw [h.k_id];linarith only [h.k]
  have hb : 0 < l*w.B+w.N := by
    unfold l N
    have he : 0 < w.A+w.v+w.B-w.C := by linarith only [h.posA,h.v,h.hB]
    linarith only [mul_pos h.posK he,h.posA,h.posB]
  obtain ⟨c,hc,u,hu,ht⟩ := algebra h.posK h.posA h.hA h.hB h.v hl hb hh
  refine ⟨c,hc,u,hu,?_⟩
  intro x hx
  rw [Gain.test,h.T₁,h.R₁]
  have hi := ht x hx (h.posB.trans_le hx)
  unfold l at hi
  unfold U₁
  linarith only [hi]

theorem award₂ : ∃ c > (0:ℝ), ∃ u > (0:ℝ), ∀ x > (0:ℝ),
    -w.U₂ w.v + u*(x-w.v)^2 ≤ Gain.test w.f c (-x) := by
  let l := 2*w.k+1
  let n := (w.k+1)*w.v+w.k*(w.A+w.B+w.C)
  have hl : 0 < l := by unfold l; linarith only [h.k]
  have hh : 0 ≤ Gain.m w.f := by unfold Gain.m; rw [h.k_id];linarith only [h.k]
  have hb : 0 < l*(-w.C)+n := by
    unfold l n
    linarith only [mul_pos (sub_pos.mpr h.k) h.hC,mul_pos h.posK (sub_pos.mpr (h.hB.trans h.hA)),
      mul_pos h.posK (sub_pos.mpr h.hB),mul_pos h.posK h.v,h.v]
  obtain ⟨c,hc,u,hu,ht⟩ := algebra h.posK h.v ((neg_neg_of_pos h.hC).trans h.v)
    (neg_lt_neg h.hB) h.posA hl hb hh
  refine ⟨c,hc,u,hu,?_⟩
  intro x hx
  have hx' : Gain.H w.f (-x)=Gain.H w.f x := by unfold Gain.H;rw [neg_sq]
  rw [Gain.test,h.T₂,h.R₂,hx']
  have hi := ht x ((neg_neg_of_pos h.hC).trans hx).le hx
  unfold l n at hi
  unfold U₂ N
  linarith only [hi]

end Chambers.Trine.Data.Roots

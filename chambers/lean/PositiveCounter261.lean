import PositiveTests261
import TestPeriods261

/-! A noncontracting return in the one-direction opposite-root
    chart requires a negative trace at some zero on the other side. -/
open Set
noncomputable section
namespace ChamberInputs.Counter
open FourCycles
variable {p : Params} {b : Positive.Profile} {G : Orbit} {P : ℝ → ℝ} {x : ℝ}

theorem residue (hb : Positive.Represents p b) (hs : b.cutoff^2 < b.S) : 0 < p.R (-1) := by
  have hk : 0<b.k := sub_pos.mpr b.q_lt
  have hw : 1<b.cutoff := by
    unfold Positive.Profile.cutoff
    linarith only [div_pos hk b.q_pos]
  have hS : 1<b.S := by nlinarith only [hw,hs]
  have hh := hb.correction_eq (-1)
  have hv : Positive.correction p (-1)<0 := by
    rw [hh]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (by linarith only [b.ρ_pos])) (by linarith)
  rw [Positive.correction] at hv
  have hA := hb.A ▸ b.A_pos
  have hp : 0<p.β := pos_of_mul_neg_left (show p.β*(-1-p.A)<0 by linarith only [hv]) (by linarith)
  exact (div_pos_iff_of_pos_right (show 0<1+p.A by linarith)).mp hp

def quartic (p : Params) (t : ℝ) :=
  p.q*(p.A*p.t)^2*t^4 + (1-p.A)*(p.A*p.t)*t^3 + (p.j-p.A*p.t)*t^2 - p.e*t + p.C

theorem value {t : ℝ} (ht : t≠0) : quartic p t = t^2*p.R (-1/t) := by
  unfold quartic Params.R
  rw [p.xNull_eq]
  field_simp;ring

theorem companion (h : p.saddleRange) (hc : p.C<0) (hr : 0<p.R (-1)) :
    ∃ n : Plane, p.field.eval n=0 ∧ n.2<0 ∧ p.field.trace n<0 := by
  have h₀ : quartic p 0<0 := by simpa [quartic] using hc
  have h₁ : 0<quartic p 1 := by rw [value one_ne_zero]; simpa using hr
  have hv : Continuous (quartic p) := by unfold quartic;fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc zero_le_one hv.continuousOn ⟨h₀.le,h₁.le⟩
  have ha : 0<x := hx.1.lt_of_ne (fun e => h₀.ne (e.symm ▸ he))
  have hb : x<1 := hx.2.lt_of_ne (fun e => h₁.ne' (e ▸ he))
  let y := -1/x
  have hy : y < -1 := (div_lt_iff₀ ha).mpr (by linarith only [hb])
  have hn : y<0 := hy.trans (by norm_num)
  rw [value ha.ne'] at he
  have hr' : p.R y=0 := (mul_eq_zero.mp he).resolve_left (by positivity)
  let n := (p.xNull y,y)
  have hq := h.2.2.2
  have he : p.field.eval n=0 := by
    apply Prod.ext
    · simp [n,Params.field,Field.eval,Poly.eval]
      unfold Params.R at hr';linarith only [hr']
    simp [n,Params.field,Field.eval,Poly.eval,Params.xNull]
    field_simp [hn.ne];ring
  have hf : p.field.trace n=p.h y := by
    simp [n,Params.h,Field.trace,Params.field,Poly.dx,Poly.dy,Params.xNull]
    field_simp [hn.ne];ring
  refine ⟨n,he,hn,?_⟩
  rw [hf]
  exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith only [hn,h.1]) (by linarith only [hy])) hn

theorem contracts (h : p.saddleRange) (hq : 0<p.q) (hk : 0<p.k)
    (hc : 1+4*p.k*p.C < 0) (hu : ∀ n, p.field.eval n=0 → n.2<0 → 0≤p.field.trace n)
    (hG : G⊆upperHalfPlane) (hP : ReturnAt p.field G P x) : deriv P x<1 := by
  by_contra! hn
  obtain ⟨b,hb,hs⟩ := positive_one_profile h hq hk hc hG hP hn
  have hc' : p.C<0 := by
    by_contra! he
    linarith only [hc,mul_nonneg hk.le he]
  obtain ⟨n,he,hy,ht⟩ := companion h hc' (residue hb hs)
  exact ht.not_ge (hu n he hy)

end ChamberInputs.Counter

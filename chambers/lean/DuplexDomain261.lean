import OvalEnds261

/-! A noncontracting return over a source requires strictly
large index and a strictly asymmetric pair of damping residues. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open FourCycles
variable {p : Params} {a : Plane} {b : Positive.Profile} {G : Orbit} {P : ℝ → ℝ} {x : ℝ}

def quartic (p : Params) (y : ℝ) :=
  p.q*(p.A*p.t)^2 - (1-p.A)*(p.A*p.t)*y + (p.j-p.A*p.t)*y^2 + p.e*y^3 + p.C*y^4
theorem value {y : ℝ} (hy : y≠0) : quartic p y=y^2*p.R y := by
  unfold quartic Params.R
  rw [p.xNull_eq];field_simp;ring

theorem front (hp : p.saddleRange) (hq : 0<p.q)
    (hz : ∀ a, p.field.eval a=0 → 0<a.2 → 0<p.field.trace a) : 0<p.R p.A := by
  by_contra! hn
  have ht : 0<p.t := by unfold Params.t;positivity
  have ha := hp.1
  have h₀ : 0<quartic p 0 := by simp [quartic];positivity
  have h₁ : quartic p p.A≤0 := by rw [value ha.ne'];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  have hc : Continuous (quartic p) := by unfold quartic;fun_prop
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' ha.le hc.continuousOn ⟨h₁,h₀.le⟩
  have hv : 0<y := hy.1.lt_of_ne (fun e => h₀.ne' (e.symm ▸ he))
  rw [value hv.ne'] at he
  have hf := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hv.ne')
  have hd : p.field.eval (p.xNull y,y)=0 := by rw [p.field_nullcline hv.ne',hf];rfl
  have ho := hz (p.xNull y,y) hd hv
  rw [p.trace_nullcline hv.ne' (by linarith only [hq]),Params.h] at ho
  exact ho.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (by linarith only [hv])) hv.le)

theorem levels (h : Positive.Represents p b) :
    p.R p.A=b.u*b.d*(p.A+b.S) ∧ p.R (-1)=b.u*(b.ρ+1)*b.s := by
  have ha : 1+p.A≠0 := by rw [←h.A];linarith only [b.A_pos]
  have hm := h.correction_eq p.A
  have hn := h.correction_eq (-1)
  unfold Positive.correction Params.α Params.β at hm hn
  have h₁ : -p.R p.A/(1+p.A)*(1+p.A)= -p.R p.A := div_mul_cancel₀ _ ha
  have h₂ : p.R (-1)/(1+p.A)*(1+p.A)=p.R (-1) := div_mul_cancel₀ _ ha
  unfold Positive.Profile.d Positive.Profile.s
  rw [h.A]
  constructor
  · linarith only [hm,h₁]
  linarith only [hn,h₂]

theorem offset (h : Positive.Represents p b) :
    p.R (-1)-p.R p.A=(1+p.A)*b.u*(b.s-b.d) := by
  rw [(levels h).1,(levels h).2]
  unfold Positive.Profile.d Positive.Profile.s;rw [h.A];ring

theorem necessary (hp : p.saddleRange) (hq : 0<p.q) (hk : 0<p.k)
    (hc : 1+4*p.k*p.C<0) (hz : 0<p.R p.A)
    (hG : G⊆upperHalfPlane) (hP : ReturnAt p.field G P x) (hn : 1≤deriv P x) :
    ∃ b : Positive.Profile, Positive.Represents p b ∧ 0<b.d ∧ One.SourceDomain p b := by
  obtain ⟨b,h,_⟩ := ChamberInputs.positive_one_profile hp hq hk hc hG hP hn
  rw [(levels h).1] at hz
  have hd := pos_of_mul_pos_right (pos_of_mul_pos_left hz (add_pos hp.1 b.S_pos).le) b.u_pos.le
  rcases (ChamberInputs.positive_source_domain hp h hd hG hP hn).2.2 with he|he
  · exact ⟨b,h,hd,he⟩
  exact (hc.not_ge he.2.1).elim

theorem asymmetric (hb : Positive.Represents p b) (h : One.SourceDomain p b) :
    p.R p.A<p.R (-1) := by
  apply sub_pos.mp
  rw [offset hb]
  have hd : b.d<b.s := lt_of_not_ge (fun he => h.criterion (b.criterion_of_le he))
  exact mul_pos (mul_pos (add_pos zero_lt_one (hb.A ▸ b.A_pos)) b.u_pos) (sub_pos.mpr hd)
end Chambers.Fence.Two

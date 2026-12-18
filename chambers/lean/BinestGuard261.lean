import BinestValid261

/-! The old periodic disk traps the perturbed field until
both marked traces vanish. -/
open Set
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine Wheel
variable {w : Data} {t c : ℝ}

theorem Roots.shift_trace (h : w.Roots) (t : ℝ) :
    tr (w.alt (t*w.target)) w.a=(1-t)*tr w.wall w.a := by
  have he := w.altL h.A.ne' 0
  rw [show w.alt 0=w.wall by simp [alt]] at he
  rw [altL _ h.A.ne',h.eta,he]
  unfold Data.eta;ring

theorem Roots.inward (h : w.Roots) (hq : w.q<0) (ht : 0 ≤ t) :
    0 ≤ handed w.wall w.a * (w.q*(t*w.target)) := by
  have he := w.altL h.A.ne' 0
  rw [show w.alt 0=w.wall by simp [alt]] at he
  rw [handed,he,show (jac w.wall w.a).1.2=w.a.2 by simp [jac,wall,form,Chart.rect]]
  have ha := (w.sides h).1
  have hp := mul_nonneg (mul_nonneg (neg_nonneg.mpr hq.le) ht) (sq_nonneg w.target)
  have hs := mul_pos (mul_pos (add_pos zero_lt_one (mul_pos h.B ha)) ha) h.W
  rw [Data.eta,←h.target]
  linarith only [mul_nonneg hp hs.le]

theorem alt_zero {p : Plane} (hq : w.q ≠ 0) (hp : w.H p ≠ 0) (hv : vel (w.alt c) p=0) :
    vel w.wall p=0 := by
  have h₁ := w.alt_x c p
  have h₂ := w.alt_y c p
  rw [hv] at h₁ h₂
  simp only [Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero] at h₁ h₂
  have hl := (mul_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_right hp)).resolve_left hq
  rw [hl,mul_zero,zero_mul,add_zero] at h₂
  apply Prod.ext
  · rw [split_x,hl,←h₂];simp
  rw [wall_y,←h₂];rfl

theorem Band.roll (h : w.Band w.right) (hq : w.q < 0) (ht : t ∈ Icc (0:ℝ) 1) :
    (w.roll (t*w.target)).Band (w.roll (t*w.target)).right := by
  let c := t*w.target
  let z := w.roll c
  have hr := h.valid.roots
  obtain ⟨hn,he⟩ := hr.map_pos ht
  have hv := h.roll_valid hq ht
  have hu := hv.roots
  have cp := roll_push hn he (hr.vpos hq hn he)
  have ha : act (w.mat c) w.a+w.vec c = z.a := loc_a hn he hr
  refine ⟨hv,?_,hu.right_present⟩
  have hc : Tests.Present (field (w.alt c)) w.a := by
    by_cases hzero : tr (w.alt c) w.a = 0
    · exact .inl ((field_trace _ _).trans hzero)
    have htr := hr.shift_trace t
    have h₁ : (1-t)*tr w.wall w.a ≠ 0 := by rwa [←htr]
    have h₂ := lt_of_le_of_ne (sub_nonneg.mpr ht.2) (left_ne_zero_of_mul h₁).symm
    have hpos : 0 < tr w.wall w.a*tr (w.alt c) w.a := by
      rw [htr];linarith only [mul_pos h₂ (sq_pos_of_ne_zero (right_ne_zero_of_mul h₁))]
    have h₃ : vel (w.alt c) w.a = 0 := (frame_zeros cp _).mp (by rw [ha];exact (z.poles hu _).1)
    have h₄ : 0 < det (w.alt c) w.a := by rw [←(cp.eigenvalues w.a).2,ha];exact (z.indices hu _).1
    have hs := simple_push cp.inverse (z.simple hu _)
    have hi : ¬badInfinity (w.alt c) := fun h' => (z.inf hv).1 (cp.infinity h')
    apply carry (g:=w.wall) h.l (w.poles hr _).1 hpos h₃ h₄ hs hi
    intro K hK p hp
    have hH := guarded_disk hr hq hK hp
    have hy := hK.positive (w.rectangular _) one_ne_zero (w.sides hr).1 hp
    refine ⟨fun h' => hK.sole hp (alt_zero hq.ne hH.ne' h'),?_⟩
    rw [alt_cross]
    have hh := mul_nonneg (sq_nonneg (w.L p)) (mul_pos (add_pos zero_lt_one (mul_pos hr.B hy)) hH).le
    change 0 ≤ handed w.wall w.a*(w.q*(t*w.target)*w.L p^2*(1+w.B*p.2)*w.H p)
    linarith only [mul_nonneg (hr.inward hq ht.1) hh]
  have hf := present_push cp hc
  rw [ha] at hf
  exact hf
end Chambers.Binest.Data

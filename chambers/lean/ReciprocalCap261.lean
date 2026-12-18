import ReciprocalScale261

/-! A smooth cutoff at the small end of the upper chart. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart.Gain

def cap (t : ℝ) := max 0 t

theorem rate_cap (t : ℝ) : HasDerivAt (fun x => (cap x)^2) (2*cap t) t := by
  have hd : HasDerivAt (fun x : ℝ => x^2) (2*t) t := ((hasDerivAt_id t).pow 2).congr_deriv (by simp)
  have step (ht : 0 ≤ t) : HasDerivWithinAt (fun x => (cap x)^2) (2*cap t) (Ici 0) t := by
    rw [show cap t = t from max_eq_right ht]
    exact hd.hasDerivWithinAt.congr (by intro x hx;simp [cap,max_eq_right (show 0 ≤ x from hx)])
      (by simp [cap,max_eq_right ht])
  have stop (ht : t ≤ 0) : HasDerivWithinAt (fun x => (cap x)^2) (2*cap t) (Iic 0) t := by
    rw [show cap t = 0 from max_eq_left ht,mul_zero]
    exact (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr
      (by intro x hx;simp [cap,max_eq_left (show x ≤ 0 from hx)]) (by simp [cap,max_eq_left ht])
  rcases lt_trichotomy t 0 with h|rfl|h
  · exact (stop h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((stop le_rfl).union (step le_rfl)).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)
  exact (step h.le).hasDerivAt (Ici_mem_nhds h)

def capD (r h t : ℝ) := (cap (r-t))^2 + h

def capped (q r h : ℝ) (hq : 0 < q) (hh : 0 < h) : Scale where
  c t := q*h/capD r h t
  c' t := 2*q*h*cap (r-t)/(capD r h t)^2
  pos t := by unfold capD;positivity
  cont := by
    have he (x : ℝ) : (capD r h x)^2 ≠ 0 := by unfold capD;positivity
    exact (by unfold cap;fun_prop : Continuous (fun t : ℝ => 2*q*h*cap (r-t))).div
      (by unfold capD cap;fun_prop) he
  slope t := by
    have he : capD r h t ≠ 0 := by unfold capD;positivity
    have hs : HasDerivAt (capD r h) (-2*cap (r-t)) t := by
      have hd : HasDerivAt (fun x : ℝ => r-x) (-1) t := (hasDerivAt_id t).const_sub r
      apply (((rate_cap (r-t)).comp t hd).add_const h).congr_deriv
      ring
    apply ((hasDerivAt_const t (q*h)).div hs he).congr_deriv
    ring

variable {r q h : ℝ} (hq : 0 < q) (hh : 0 < h)

theorem uncapped {t : ℝ} (ht : r ≤ t) : (capped q r h hq hh).c t = q ∧
    (capped q r h hq hh).c' t = 0 := by
  simp [capped,capD,cap,max_eq_left (sub_nonpos.mpr ht),hh.ne']

theorem cap_mode {t : ℝ} (ht : t ≤ r) :
    let a := capped q r h hq hh
    let S := (r-t)^2+h
    a.c t*S = q*h ∧ a.c' t*S = 2*(r-t)*a.c t ∧ 0 ≤ a.c' t := by
  have he : 0 ≤ r-t := sub_nonneg.mpr ht
  simp only [capped,capD,cap,max_eq_right he]
  refine ⟨by field_simp,by field_simp,by positivity⟩

end Chambers.Chart.Gain

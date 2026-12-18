import Wheel261

/-! A continuous cut increasing across the first ray and
decreasing across the second. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {v w q p : Plane}

def Ray (v q : Plane) := ∃ r > (0:ℝ), q = r • v
theorem Ray.refl (v : Plane) : Ray v v := ⟨1,zero_lt_one,by simp⟩
theorem Ray.symm (h : Ray v q) : Ray q v := by
  obtain ⟨r,hr,rfl⟩ := h
  exact ⟨r⁻¹,inv_pos.mpr hr,by rw [inv_smul_smul₀ hr.ne']⟩
theorem Ray.trans (h : Ray v w) (g : Ray w q) : Ray v q := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := g
  exact ⟨s*r,mul_pos hs hr,smul_smul _ _ _⟩
theorem Ray.ne (h : Ray v q) (hv : v ≠ 0) : q ≠ 0 := by
  obtain ⟨r,hr,rfl⟩ := h
  exact smul_ne_zero hr.ne' hv

theorem wedge_fixed (p : Plane) : wedge p p = 0 := by unfold wedge; ring
theorem wedge_flip (p q : Plane) : wedge p q = -wedge q p := by unfold wedge; ring
theorem wedge_scale₁ (p q : Plane) (r : ℝ) : wedge (r • p) q = r*wedge p q := by simp [wedge]; ring
theorem wedge_scale₂ (p q : Plane) (r : ℝ) : wedge p (r • q) = r*wedge p q := by simp [wedge]; ring
theorem wedge_cont (p : Plane) : Continuous (wedge p) := by unfold wedge; fun_prop

theorem Ray.zero (h : Ray v q) : wedge v q = 0 := by
  obtain ⟨r,hr,rfl⟩ := h
  rw [wedge_scale₂,wedge_fixed,mul_zero]

def matched (L : Plane → ℝ) (q : Plane) (r : ℝ) :=
  L =ᶠ[𝓝 q] fun p => r * wedge q p

structure Split (v w : Plane) (L : Plane → ℝ) : Prop where
  cont : Continuous L
  above : ∀ q, Ray v q → ∃ k > 0, matched L q k
  roots : ∀ q, q ≠ 0 → L q = 0 → Ray v q ∨ (Ray w q ∧ ∃ k < 0, matched L q k)

private theorem matched_ray {L : Plane → ℝ} {r : ℝ} (h : Ray v q)
    (he : L =ᶠ[𝓝 q] fun x => r*wedge v x) : ∃ t > 0, matched L q (r*t) := by
  obtain ⟨s,hs,rfl⟩ := h.symm
  exact ⟨s,hs,by simpa [matched,wedge_scale₁,mul_assoc] using he⟩

private theorem matched_pos {L : Plane → ℝ} (h : Ray v q) (he : L =ᶠ[𝓝 q] wedge v) :
    ∃ t > 0, matched L q t := by
  simpa using matched_ray (r:=1) h (by simpa using he)

private theorem matched_neg {L : Plane → ℝ} (h : Ray v q)
    (he : L =ᶠ[𝓝 q] fun x => -wedge v x) : ∃ t < 0, matched L q t := by
  obtain ⟨t,ht,hv⟩ := matched_ray (r:= -1) h (by simpa using he)
  exact ⟨-1*t,by linarith,hv⟩

def strip (v w : Plane) (q : Plane) := min (wedge v q) (-wedge w q)

theorem split_pos (h : 0 < wedge v w) : Split v w (strip v w) := by
  have hv : v ≠ 0 := by rintro rfl; simp [wedge] at h
  have hw : w ≠ 0 := by rintro rfl; simp [wedge] at h
  refine ⟨(wedge_cont v).min (wedge_cont w).neg,?_,?_⟩
  · intro q hq
    apply matched_pos hq
    have hh : wedge v q < -wedge w q := by
      rw [hq.zero]
      obtain ⟨r,hr,rfl⟩ := hq
      rw [wedge_scale₂,wedge_flip w v]
      nlinarith only [mul_pos hr h]
    filter_upwards [(wedge_cont v).continuousAt.eventually_lt (wedge_cont w).neg.continuousAt hh]
      with x hx
    exact min_eq_left hx.le
  intro q hq hz
  rcases le_total (wedge v q) (-wedge w q) with ha|ha
  · rw [strip,min_eq_left ha] at hz
    obtain ⟨r,hr⟩ := Equator.proportional hv hz
    have hn : r ≠ 0 := by rintro rfl; exact hq (by simpa using hr)
    rw [hz,hr,wedge_scale₂,wedge_flip w v] at ha
    have hp : 0 ≤ r := by
      by_contra! he
      nlinarith only [ha,mul_neg_of_neg_of_pos he h]
    exact .inl ⟨r,hp.lt_of_ne' hn,hr⟩
  · rw [strip,min_eq_right ha,neg_eq_zero] at hz
    obtain ⟨r,hr⟩ := Equator.proportional hw hz
    have hn : r ≠ 0 := by rintro rfl; exact hq (by simpa using hr)
    have hp : 0 ≤ r := by
      rw [hz,neg_zero,hr,wedge_scale₂] at ha
      exact nonneg_of_mul_nonneg_left ha h
    have ht : Ray w q := ⟨r,hp.lt_of_ne' hn,hr⟩
    refine .inr ⟨ht,matched_neg ht ?_⟩
    have hh : -wedge w q < wedge v q := by
      rw [hz,neg_zero,hr,wedge_scale₂]
      exact mul_pos (hp.lt_of_ne' hn) h
    filter_upwards [(wedge_cont w).neg.continuousAt.eventually_lt (wedge_cont v).continuousAt hh]
      with x hx
    exact min_eq_right hx.le

theorem split_neg (h : wedge v w < 0) : Split v w (fun p => -strip w v p) := by
  have hs := split_pos (v:=w) (w:=v) (by rw [wedge_flip]; exact neg_pos.mpr h)
  have hv : v ≠ 0 := by rintro rfl; simp [wedge] at h
  refine ⟨hs.cont.neg,?_,?_⟩
  · intro q hq
    have ht : 0 < wedge w q := by
      obtain ⟨r,hr,rfl⟩ := hq
      rw [wedge_scale₂,wedge_flip]
      exact mul_pos hr (neg_pos.mpr h)
    apply matched_pos hq
    have hl : -wedge v q < wedge w q := by rw [hq.zero,neg_zero]; exact ht
    filter_upwards [(wedge_cont v).neg.continuousAt.eventually_lt (wedge_cont w).continuousAt hl]
      with x hx
    change -min (wedge w x) (-wedge v x) = _
    rw [min_eq_right (show -wedge v x ≤ wedge w x from hx.le),neg_neg]
  · intro q hq hz
    rcases hs.roots q hq (neg_eq_zero.mp hz) with hr|hr
    · obtain ⟨k,hk,hk'⟩ := hs.above q hr
      refine .inr ⟨hr,-k,neg_neg_of_pos hk,?_⟩
      filter_upwards [hk'] with x hx
      rw [hx,neg_mul]
    · exact .inl hr.1

theorem split_any (hv : v ≠ 0) (hw : w ≠ 0) (hn : ¬Ray v w) : ∃ L, Split v w L := by
  rcases lt_trichotomy (wedge v w) 0 with h|h|h
  · exact ⟨_,split_neg h⟩
  swap
  · exact ⟨_,split_pos h⟩
  obtain ⟨t,ht⟩ := Equator.proportional hv h
  have ht' : t < 0 := by
    rcases lt_trichotomy t 0 with h|rfl|h
    · exact h
    · exact (hw (by simpa using ht)).elim
    · exact (hn ⟨t,h,ht⟩).elim
  refine ⟨wedge v,wedge_cont v,fun q hq => matched_pos hq EventuallyEq.rfl,?_⟩
  intro q hq he
  obtain ⟨r,hr⟩ := Equator.proportional hv he
  have hn' : r ≠ 0 := by rintro rfl; exact hq (by simpa using hr)
  rcases lt_or_gt_of_ne hn' with h|h
  · have hm : Ray w q := ⟨r/t,div_pos_of_neg_of_neg h ht',by rw [ht,smul_smul,div_mul_cancel₀ _ ht'.ne,hr]⟩
    refine .inr ⟨hm,r⁻¹,inv_neg''.mpr h,?_⟩
    exact Eventually.of_forall fun x => by simp [hr,wedge_scale₁,hn']
  · exact .inl ⟨r,h,hr⟩

end Chambers.Wheel

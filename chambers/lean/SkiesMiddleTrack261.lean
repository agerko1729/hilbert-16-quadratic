import SkiesMiddleFace261

/-! Normalize the shear parameter by the trace at the
middle equilibrium. Its sign is the physical trace sign. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
def rate (w : Data) := w.U₁ w.C
def atRate (w : Data) (t : ℝ) := w.skew (t-rate w)
def Wake (w : Data) := ∃G,Binest.Circle w.f w.q G
variable {w : Data} {s t : ℝ}
@[simp] theorem rt (w : Data) (t : ℝ) : rate (atRate w t)=t := by unfold atRate rate Data.U₁ Data.N Data.skew;ring
@[simp] theorem rt_self (w : Data) : atRate w (rate w)=w := by rw [atRate,sub_self,w.skew_zero]
theorem rt_common (w : Data) (t : ℝ) : Common (atRate w t) w := ⟨rfl,rfl,rfl,rfl⟩
theorem rt_smooth (w : Data) (t : ℝ) : Data.Smooth (atRate w) t := by
  constructor <;> unfold atRate Data.skew <;> fun_prop
variable (h : w.Roots)
include h
theorem at_roots (t : ℝ) : (atRate w t).Roots := h.turn _
theorem at_rate (t : ℝ) : w.C*tr (atRate w t).f w.q=t := ((at_roots h t).tq).trans (rt _ _)
theorem at_weak : Weak (atRate w 0) := (mul_eq_zero.mp (at_rate h 0)).resolve_left h.hC.ne'
theorem at_sheet (hu : 0<test w) : Sheet (atRate w 0) := ⟨at_roots h 0,at_weak h,hu⟩
theorem at_det (t : ℝ) : det (atRate w t).f (atRate w t).q=det w.f w.q :=
  mul_left_cancel₀ (pow_ne_zero 2 h.hC.ne') (((at_roots h t).dq).trans h.dq.symm)
theorem at_turns (ht : Turns w) (hs : t∈Icc 0 (rate w)) : Turns (atRate w t) := by
  have he := at_rate h t
  have hh := nonneg_of_mul_nonneg_right (he.symm ▸ hs.1) h.hC
  have hv := le_of_mul_le_mul_left (he.trans_le (hs.2.trans_eq h.tq.symm)) h.hC
  unfold Turns
  rw [at_det h]
  exact (pow_le_pow_left₀ hh hv 2).trans_lt ht
theorem at_pos (ht : 0<t) : 0<tr (atRate w t).f (atRate w t).q := pos_of_mul_pos_right (ht.trans_eq (at_rate h t).symm) h.hC.le
theorem at_neg (ht : t<0) : tr (atRate w t).f (atRate w t).q<0 := neg_of_mul_neg_right ((at_rate h t).trans_lt ht) h.hC.le
theorem core_eq : core w=change Id2 (-w.q) w.f := (move h).unique (change_spec _ _ _ (move h).nonsingular)
theorem continuous_core : Continuous (fun t=>core (atRate w t)) := by
  have he (t : ℝ) : core (atRate w t)=change Id2 (-w.q) (atRate w t).f := core_eq (at_roots h t)
  simp only [he]
  have hc : Continuous (fun t=>(atRate w t).f) := by
    simp only [atRate,h.tilt];exact (Tilt.cont w.f).comp (continuous_id.sub continuous_const)
  exact change_cont continuous_const continuous_const hc (fun _=>(move h).nonsingular)
theorem Wake.recedes (hw : Wake w) (ht : t∈Ico (rate w) 0) : Wake (atRate w t) := by
  have hm : tr w.f w.q<0 := neg_of_mul_neg_right (h.tq.trans_lt (ht.1.trans_lt ht.2)) h.hC.le
  have hz := at_neg h ht.2
  obtain ⟨G,hG⟩ := hw
  have hh : Tests.Present (field w.f) w.q := .inr ⟨G,hG.orbit,hG.around⟩
  have he := h.lift_shear (sub_nonneg.mpr ht.1) hh h.marked.2.1
    (by rw [handed,Tilt.hand h.chart.1];exact mul_nonpos_of_nonpos_of_nonneg hm.le (center_level h).le)
    (mul_pos_of_neg_of_neg hm hz)
  obtain ⟨H,hH,hr⟩ := he.resolve_left (by rw [field_trace];exact hz.ne)
  exact ⟨H,hH,hr,(at_roots h t).zn.2.1⟩
theorem sink_end (hu : 0<test w) (hw : Wake w) (hs : tr w.f w.q<0) (hv : Lifted (-1) (atRate w 0)) :
    Lane (-1) w (atRate w 0) := by
  have ht : rate w<0 := h.tq.symm.trans_lt (mul_neg_of_pos_of_neg h.hC hs)
  have hl (t : ℝ) (hx : t∈Icc (rate w) 0) : Lifted (-1) (atRate w t) := by
    rcases hx.2.eq_or_lt with rfl|hh
    · exact hv
    exact lit_lift (at_roots h t) hu (.inr ⟨by rw [neg_one_mul,neg_pos];exact at_neg h hh,
      hw.recedes h ⟨hx.1,hh⟩⟩) (.inl rfl)
  simpa only [rt_self] using arc ht.le (fun _ _=>rt_smooth _ _) (fun _ _=>at_roots h _) hl
end Chambers.Skies.Median
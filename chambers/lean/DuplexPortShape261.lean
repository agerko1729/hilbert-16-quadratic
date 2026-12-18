import DuplexBand261

/-! Exact tests for the two-station Hopf sheet. -/
open Set
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Two (Bay Below model quartic)
open Ascend (vertex Short score)
variable {p : Params} {m : Plane}

theorem scale (h : Bay p) : p.θ<0 := by
  have hv := mul_neg_of_neg_of_pos h.gap (sq_pos_of_ne_zero h.range.2.2.2)
  unfold Params.θ
  have ht : p.q*(1+p.q)/(p.k*(1+2*p.q)^2)< -p.C :=
    (div_lt_iff₀ (mul_pos h.k (sq_pos_of_ne_zero h.range.2.2.2))).mpr (by nlinarith only [hv])
  linarith only [ht]

theorem at_null (h : Bay p) : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [h.A.ne']
theorem at_zero (h : Bay p) (he : p.R p.A=0) : p.field.eval (vertex p)=0 := by
  rw [vertex,←at_null h,p.field_nullcline h.A.ne',he];rfl
theorem Outline.wall (h : Outline p m) (he : p.R p.A=0) : Wall p := by
  have hv := h.only _ (at_zero h.toBay he) h.A
  rw [←hv] at h
  exact ⟨h.toBay,⟨⟨h.toBay.range,h.q,h.k,by simp [Params.α,he],scale h.toBay,
    div_pos (h.down (-1) ⟨le_rfl,by norm_num⟩) (add_pos zero_lt_one h.A)⟩,h.det⟩,h.down,h.only⟩

theorem wall (h : Bay p) (he : p.R p.A=0) (hd : Below p) (hu : Short p) : Wall p := by
  have hg := h.ascend.weak he hu.soft
  have hz := at_zero h he
  have hs : 0<p.field.det (vertex p) := by
    rw [(Ascend.zero_form h.ascend hz).2.2.2.1]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.A) hg
  have hf : Outline p (vertex p) := by
    refine ⟨h,hd,hz,h.A,hs,?_⟩
    intro v hv hpos
    obtain ⟨_,hx,hr,_⟩ := Ascend.zero_form h.ascend hv
    have hl := le_of_not_gt (fun hy => (hu _ ⟨hpos,hy⟩).ne' hr)
    have hh : v.2=p.A := by
      rcases hl.eq_or_lt with e|e
      · exact e.symm
      exact h.ascend.unique hl hr (h.ascend.positive e hr he.ge).le le_rfl he hg.le
    exact Prod.ext (by rw [hx,hh,at_null h];rfl) hh
  exact hf.wall he

theorem Wall.root (h : Wall p) : p.R p.A=0 := (Ascend.zero_form h.bay.ascend h.focus.zero).2.2.1
theorem Wall.short (h : Wall p) : Short p := by
  intro y hy
  by_contra! hn
  have hc : Continuous (quartic p) := by unfold quartic;fun_prop
  have h₀ : 0<quartic p 0 := by
    have := h.bay.A;have := h.bay.q;have := h.bay.t;simp [quartic];positivity
  have hv : quartic p y≤0 := by rw [Two.value hy.1.ne'];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hy.1.le hc.continuousOn ⟨hv,h₀.le⟩
  have hh := hx.1.lt_of_ne (fun ht => h₀.ne' (ht.symm ▸ he))
  rw [Two.value hh.ne'] at he
  have hr := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hh.ne')
  have hg := h.only (p.xNull x,x) (by rw [p.field_nullcline hh.ne',hr];rfl) hh
  exact (hx.2.trans_lt hy.2).ne (congrArg Prod.snd hg)
theorem Wall.pref (h : Wall p) : Port.first p=score p*(p.A/(Ascend.omega p)^3) := by
  rw [←mul_div_assoc,eq_div_iff (pow_ne_zero _ h.focus.pos.ne')]
  exact (mul_comm _ _).trans (h.focus.first.trans (mul_comm _ _))
theorem Wall.ratio (h : Wall p) : 0<p.A/(Ascend.omega p)^3 := div_pos h.bay.A (pow_pos h.focus.pos _)
theorem Wall.gt (h : Wall p) : 0<Port.first p ↔ 0<score p := by rw [h.pref,mul_pos_iff_of_pos_right h.ratio]
theorem Wall.lt (h : Wall p) : Port.first p<0 ↔ score p<0 := by
  rw [h.pref];exact ⟨fun hh => neg_of_mul_neg_left hh h.ratio.le,fun hh => mul_neg_of_neg_of_pos hh h.ratio⟩
theorem Wall.eq (h : Wall p) : Port.first p=0 ↔ score p=0 := by simp [h.pref,h.ratio.ne']
theorem Wall.index (h : Wall p) (hs : 0≤score p) : p.k<p.q*p.A := by
  have ht := mul_neg_of_pos_of_neg (mul_pos h.bay.k (sq_pos_of_pos (add_pos zero_lt_one h.bay.A))) h.focus.scale
  unfold score at hs
  exact sub_pos.mp (pos_of_mul_pos_left (show 0<(p.q*p.A-p.k)*p.β by linarith only [ht,hs]) h.focus.amplitude.le)
end Chambers.Fence.Port
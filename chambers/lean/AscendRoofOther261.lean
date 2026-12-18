import AscendFour261

/-! A saturated larger chart has a unique regular
opposite source in reversed time. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
variable {p : Params} {b : FourCycles.Positive.Profile}

theorem LargerSide.right_neg (h : LargerSide p) : ∃ y,p.A<y ∧ p.R y<0 := by
  let Q := fun t => p.q*(p.A*p.t)^2*t^4-(1-p.A)*p.A*p.t*t^3+
    (p.j-p.A*p.t)*t^2+p.e*t+p.C
  have hc : Continuous Q := by unfold Q;fun_prop
  have hv : Q 0<0 := by simpa [Q] using h.down
  obtain ⟨t,ht,hv⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (1/p.A) from
    Ioo_mem_nhdsGT (one_div_pos.mpr h.pos)).and
    ((hc.continuousAt.eventually_mem (Iio_mem_nhds hv)).filter_mono nhdsWithin_le_nhds)).exists
  have he : p.R (1/t)*t^2=Q t := by
    have := ht.1
    have := h.left
    unfold Params.R Params.xNull Q Params.t
    field_simp;ring
  exact ⟨1/t,(lt_div_iff₀ ht.1).mpr (by linarith only [(lt_div_iff₀ h.pos).mp ht.2]),
    neg_of_mul_neg_left (he.trans_lt hv) (sq_nonneg _)⟩

theorem FullBox.lower_source (h : FullBox p b) (hp : LargerSide p) (hs : Short p) :
    ∃ a, Well p.flipped a ∧ 0<p.flipped.field.trace a := by
  let r := p.flipped
  have hr := hp.mirror
  have hα : 0<r.R r.A := by
    change 0<p.flipped.R (1/p.A)
    rw [p.flipped_R hp.pos.ne',show -p.A*(1/p.A)= -1 by have := hp.pos;field_simp]
    exact div_pos (h.opposite ⟨le_rfl,by norm_num⟩) (sq_pos_of_pos hp.pos)
  obtain ⟨y,hy,hneg⟩ := hr.right_neg
  have hc : ContinuousOn r.R (Icc r.A y) := by
    intro t ht
    exact (FourCycles.Confinement.slope_deriv r (hr.pos.trans_le ht.1).ne').continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hy.le hc ⟨hneg.le,hα.le⟩
  have hv : r.A<z := hz.1.lt_of_ne (fun e => hα.ne' (e.symm ▸ he))
  have hpos := hr.pos.trans hv
  let a := (r.xNull z,z)
  have hm : r.field.eval a=0 := by unfold a;rw [r.field_nullcline hpos.ne',he];rfl
  refine ⟨a,h.lower_well hp hs hm hpos,?_⟩
  rw [Params.mark_trace hr.hp hpos hm,Params.h]
  exact div_pos (mul_pos (sub_pos.mpr hv) (add_pos zero_lt_one hpos)) hpos

end Chambers.Ascend
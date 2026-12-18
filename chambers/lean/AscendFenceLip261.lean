import AscendFenceRegion261

/-! The unique marked equilibrium lies strictly to the
left of the upper comparison graph. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Fence Flight)
variable {p : Params} {m : Plane}

namespace Well
variable (h : Well p m)
include h

def lip (_h : Well p m) (u : Fence p) := u.path m.2-m.1
theorem lip_at (u : Fence p) (x : ℝ) : launch m x∈u.sector ↔ x<h.lip u := by
  change 0<(launch m x).2 ∧ 0<u.span (launch m x) ↔ _
  have he : (launch m x).2=m.2 := by simp [launch]
  rw [u.span_eq _ (he.symm ▸ h.upper),he,mul_pos_iff_of_pos_right h.upper]
  simp only [h.upper,true_and,lip]
  change 0<u.path m.2-(m.1+x) ↔ _
  constructor <;> intro hh <;> linarith only [hh]


theorem fence_no_stop (u : Fence p) {y : ℝ} (hy : m.2≤y) :
    Flight.run p (u.tangent y) y≠0 := by
  have hp := h.upper.trans_le hy
  intro he
  let a := (p.xNull y,y)
  have hf : vel (model p) a=(p.R y,0) :=
    (evalu p _).symm.trans (p.field_nullcline hp.ne')
  have hs : u.span a=0 := by
    rw [u.span_run,hf]
    change Flight.run p (u.tangent y) y-0=0
    rw [he,sub_zero]
  have hm := u.cofactor a hp
  rw [hf,hs] at hm
  simp only [a,mul_zero,zero_sub,neg_inj] at hm
  have hh := mul_left_cancel₀ hp.ne' hm
  exact hy.not_gt ((h.sign_R hp).1.mp (hh.symm ▸ u.pos hp))

theorem fence_speed (u : Fence p) : 0<Flight.run p (u.tangent m.2) m.2 := by
  have ht : Tendsto (fun y : ℝ => Flight.reverseRun p (u.tangent y,y⁻¹)) atTop
      (𝓝 (Bautin.Sky.slope u.arc.b)) := by
    have hc : Continuous (Flight.reverseRun p) := by unfold Flight.reverseRun;fun_prop
    have hh := (hc.tendsto _).comp (u.end_high.prodMk_nhds
      (tendsto_inv_atTop_zero : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0)))
    simpa [Function.comp_def,Flight.reverseRun] using hh
  have hs := (u.arc.north.shape (sub_pos.mpr u.arc.good.upper) u.arc.good.endneg).1
  obtain ⟨y,hy,hv⟩ := ((eventually_gt_atTop m.2).and (ht.eventually (Ioi_mem_nhds hs))).exists
  have he : Flight.run p (u.tangent y) y>0 := by
    have hh := h.upper.trans hy
    have hr : Flight.run p (u.tangent y) y=Flight.reverseRun p (u.tangent y,y⁻¹)*y^2 := by
      simp only [Flight.run,Flight.reverseRun]
      field_simp
    rw [hr]
    exact mul_pos hv (sq_pos_of_pos hh)
  have hc : ContinuousOn (fun t => Flight.run p (u.tangent t) t) (Icc m.2 y) := by
    intro t ht
    have hk := (u.tangent_rate (h.upper.trans_le ht.1)).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold Flight.run
    fun_prop
  by_contra! hn
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hy.le hc ⟨hn,he.le⟩
  exact h.fence_no_stop u hy.1 he

theorem lip_pos (u : Fence p) : 0<h.lip u := by
  apply (h.lip_at u 0).mp
  have he : launch m 0=m := by simp [launch]
  rw [he]
  refine ⟨h.upper,?_⟩
  rw [u.span_run,←evalu,h.zero,Prod.snd_zero,sub_zero]
  exact h.fence_speed u

end Well
end Chambers.Ascend

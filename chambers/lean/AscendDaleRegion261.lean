import AscendMixedClock261
import AscendMixedTurn261

/-! A single upper equilibrium with positive determinant.
Every ray through it is cut off at the actual mixed separatrix. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {m : Plane} {y : ℝ}

structure Dale (p : Params) (m : Plane) : Prop where
  region : 0<p.θ
  upper : 0<m.2
  zero : p.field.eval m=0
  positive : 0<p.field.det m
  unique : ∀ b, 0<b.2 → p.field.eval b=0 → b=m

namespace Dale
variable (h : Dale p m)
include h

theorem unique_R (hy : 0<y) (he : p.R y=0) : y=m.2 := by
  have hf : p.field.eval (p.xNull y,y)=0 := by rw [p.field_nullcline hy.ne',he];rfl
  exact congrArg Prod.snd (h.unique _ hy hf)
theorem sign_R (hy : 0<y) : (0<p.R y ↔ y<m.2) ∧ (p.R y<0 ↔ m.2<y) := by
  have h₀ := Params.nullcline_of_mark h.upper h.zero
  have he : p.R m.2=0 := by
    have hz := h.zero;rw [h₀,p.field_nullcline h.upper.ne'] at hz
    exact congrArg Prod.fst hz
  have hd : p.field.det m= -m.2*slope p m.2 := by nth_rw 1 [h₀];exact det_eq p h.upper.ne'
  have hr := h.positive
  rw [hd] at hr
  have hs := neg_of_mul_pos_right hr (neg_nonpos.mpr h.upper.le)
  have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun y => -p.R y)
    (by rw [(slope_deriv p h.upper.ne').fun_neg.deriv];exact neg_pos.mpr hs) (by simp [he])
  have hc : ContinuousOn p.R (Ioi 0) := fun x hx => (slope_deriv p (ne_of_gt hx)).continuousAt.continuousWithinAt
  rcases lt_trichotomy y m.2 with h₁|rfl|h₁
  · have hp : 0<p.R y := by
      obtain ⟨v,hm,ht⟩ := ((show ∀ᶠ v in 𝓝[<] m.2,v∈Ioo y m.2 from Ioo_mem_nhdsLT h₁).and
        (hv.filter_mono nhdsWithin_le_nhds)).exists
      have hu := neg_neg_iff_pos.mp (sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hm.2))))
      by_contra! hn
      obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hm.1.le (hc.mono (fun _ h => hy.trans_le h.1)) ⟨hn,hu.le⟩
      exact (hz.2.trans_lt hm.2).ne (h.unique_R (hy.trans_le hz.1) hz')
    exact ⟨iff_of_true hp h₁,iff_of_false hp.not_gt h₁.not_gt⟩
  · simp [he]
  have hp : p.R y<0 := by
    obtain ⟨v,hm,ht⟩ := ((show ∀ᶠ v in 𝓝[>] m.2,v∈Ioo m.2 y from Ioo_mem_nhdsGT h₁).and
      (hv.filter_mono nhdsWithin_le_nhds)).exists
    have hu := neg_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hm.1))))
    by_contra! hn
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hm.2.le
      (hc.mono (fun _ hh => (h.upper.trans hm.1).trans_le hh.1)) ⟨hu.le,hn⟩
    exact (hm.1.trans_le hz.1).ne' (h.unique_R ((h.upper.trans hm.1).trans_le hz.1) hz')
  exact ⟨iff_of_false hp.not_gt h₁.not_gt,iff_of_true hp h₁⟩

theorem launch_rate (x : ℝ) : (p.field.eval (launch m x)).2=x*m.2 := by
  have he := congrArg Prod.snd h.zero
  rw [evalu,normal_eq] at he ⊢
  simp [launch] at *
  linarith only [he]

def edge (_h : Dale p m) (u : Flight p) := (u.path m.2).1-m.1
theorem sector_at (u : Flight p) (x : ℝ) : launch m x∈u.sector ↔ x<h.edge u := by
  change 0<(launch m x).2 ∧ 0<u.span (launch m x) ↔ _
  have he : (launch m x).2=m.2 := by simp [launch]
  rw [u.span_eq _ (he.symm ▸ h.upper),he,mul_pos_iff_of_pos_right h.upper]
  simp only [h.upper,true_and,edge]
  change 0<(u.path m.2).1-(m.1+x) ↔ _
  constructor <;> intro hh <;> linarith only [hh]

theorem edge_pos (u : Flight p) : 0<h.edge u := by
  apply (h.sector_at u 0).mp
  have he : launch m 0=m := by simp [launch]
  rw [he]
  refine ⟨h.upper,?_⟩
  rw [u.span_run,←evalu,h.zero,Prod.snd_zero,sub_zero]
  exact u.run_pos h.upper

end Dale
end Chambers.Ascend

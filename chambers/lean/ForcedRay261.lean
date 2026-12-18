import Forced261
import NeutralUnique261
import FoldDescent261
import HyperDense261
import Sections261

/-! Persistence in the plane is incompatible with a disappearing
    isolated quadratic contact on a transversal. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tests
open FourCycles (launch DoubleParams rayReturn)
open Perturb (coefficients)
variable {f : Coeff} {p : DoubleParams} {a : Plane} {G : Set Plane} {x : ℝ}

theorem Touches.ray (h : Touches f a (launch a x))
    (hg : (field f).PeriodicOrbit G) (hx : launch a x ∈ G)
    (hv : ((field f).eval (launch a x)).2 ≠ 0) {V : Set ℝ} (hV : V ∈ 𝓝 x) :
    ∀ᶠ g in 𝓝 f, vel g a=0 → ∃ H, (field g).PeriodicOrbit H ∧ FourCycles.Surrounds H a ∧
      ∃ r ∈ V, launch a r ∈ H := by
  let B : FourCycles.Retention.Chart := ⟨launch a x,(0,-1),by simp⟩
  have hp (y : ℝ) : B.point y=launch a (x+y) := by
    simp [B,FourCycles.Retention.Chart.point,FourCycles.Retention.Chart.dir,launch,add_assoc]
  have hn : FourCycles.wedge ((field f).eval (B.point 0)) B.dir ≠ 0 := by
    simpa [B,FourCycles.wedge,FourCycles.Retention.Chart.dir] using hv
  have cv : Tendsto (fun r : ℝ => x+r) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun r : ℝ => x+r) by fun_prop).tendsto 0
  obtain ⟨l,u,hu,hu'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (cv hV)
  obtain ⟨z,hz,_,⟨T,hT,hper⟩,rfl⟩ := hg
  obtain ⟨s,hs⟩ := hx
  have hr : z (T+s)=B.point 0 := by rw [add_comm,hper,hs,hp,add_zero]
  have hc := Capture.joint_cross (c:=FourCycles.Flow.coefficients (field f)) hT
    (fun t _ => hz.shift s t) hr hu hn
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hc
  rw [zero_add,hs] at hW
  have ct : Continuous (fun g => FourCycles.Flow.coefficients (field g)) := by
    apply continuous_pi
    intro i;fin_cases i <;> simp [field,FourCycles.Flow.coefficients] <;> constructor <;> fun_prop
  filter_upwards [ct.continuousAt.preimage_mem_nhds hU,h W hW] with g hg h' he
  obtain ⟨H,hH,ha,q,hq,hq'⟩ := h' he
  obtain ⟨_,hw,y,hy,rfl⟩ := hUW (show (FourCycles.Flow.coefficients (field g),q) ∈ U ×ˢ W from ⟨hg,hq'⟩) H hH hq
  exact ⟨H,hH,ha,x+y,hu' hy,hp y ▸ hw⟩

theorem twist_cont (p : DoubleParams) : Continuous (fun t => coefficients (p.twist t).field) := by
  apply continuous_pi
  intro i;fin_cases i <;>
    simp [coefficients,DoubleParams.twist,FourCycles.Perko.Chart.field] <;> fun_prop

theorem robust_strong (hp : p.regular)
    (hq : p.q < 0 ∨ 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (he : p.field.eval a = 0) (hy : 0 < a.2) (htr : p.field.trace a ≠ 0)
    (h : Robust (coefficients p.field) a)
    (hs : FourCycles.Surrounds G a) {P : ℝ → ℝ} {r : ℝ}
    (hr : FourCycles.ReturnAt p.field G P r) : deriv P r≠1 := by
  intro hn
  obtain ⟨x,hx,hM,hh,hd,hc,hu⟩ := ChamberInputs.strong_fold hp hq hl he hy htr hs hr hn
  have ht := h G hr.1 hs hu _ hM
  have hneg := ChamberInputs.twist_disappears he hy hx hh hd hc
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hneg
  have hv : (p.field.eval (launch a x)).2 ≠ 0 := by
    change (p.chart.field.eval (launch a x)).2 ≠ 0
    rw [FourCycles.Perko.Chart.launch_vertical he]
    positivity
  have h' := ht.ray hr.1 hM hv (inter_mem (Ioi_mem_nhds hx) hV)
  have h₀ : Tendsto (fun t => coefficients (p.twist t).field) (𝓝 0) (𝓝 (coefficients p.field)) := by
    have h₀ := (twist_cont p).tendsto 0
    rw [DoubleParams.twist_zero] at h₀
    exact h₀
  have no : ∀ᶠ t in 𝓝[<] (0:ℝ), False := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hU,
      (h₀.eventually h').filter_mono nhdsWithin_le_nhds] with t ht ht' hT
    have he' := (p.twist_stationary t a).mpr he
    obtain ⟨H,hH,hS,y,⟨hy,hy'⟩,hL⟩ := hT (by rwa [←field_eval])
    have hf := FourCycles.Confinement.periodic_fixed (F:=(p.twist t).field) hH hS he' (p.twist t).hor_T hy hL
    exact (hUV (show (t,y) ∈ U ×ˢ V from ⟨ht',hy'⟩) ht).ne hf
  exact no.exists.choose_spec

end Chambers.Tests

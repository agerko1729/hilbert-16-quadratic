import SctUnique261
import ForcedRay261
import SecCeiling261

/-! Robust existence rules out a neutral contact in a nest
    where the signed curvature and two-cycle tests hold. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open FourCycles (launch markRay rayReturn Surrounds ReturnAt)
open FourCycles.Perko.Chart
open Perturb (coefficients)
variable {p : RChart} {m : Plane} {x s : ℝ}

theorem tipped_cont (p : RChart) : Continuous (fun t => coefficients (p.tipped t).field) := by
  apply continuous_pi
  intro i;fin_cases i <;> simp [coefficients,tipped,FourCycles.Perko.Chart.field] <;> fun_prop

theorem clean_fold (hb : nearBound p m) (hs : s≠0) (hc : curvature p m s)
    (he : p.field.eval m=0) (hm : 0<m.2) (hr : Tests.Robust (coefficients p.field) m) :
    Tests.Clean p.field m := by
  intro G hi P r hP hn
  obtain ⟨x,h,hd,hg,hu⟩ := unique_fold hb hs hc he hm hi hP hn
  have ht := hr G hP.1 hi hu _ hg
  have h₀ := (h.slope hs).1.mpr hd
  have ha := (h.regular s).1
  have ha' : AnalyticAt ℝ (fun r => gap p m s (0,r)) x :=
    ha.comp (f:=fun y => (0,y)) (analyticAt_const.prod analyticAt_id)
  have hneg := ChamberInputs.disappears ha (ChamberInputs.local_maximum ha' (h.at_zero s)
    h₀ (h.fold hs hc h₀)) (h.increases hs)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hneg
  have hv : (p.field.eval (launch m x)).2 ≠ 0 := by
    rw [launch_vertical he];exact (mul_pos h.pos hm).ne'
  have h' := ht.ray hP.1 hg hv (inter_mem (Ioi_mem_nhds h.pos) hV)
  have hc : Tendsto (fun t => coefficients (p.tipped (s*t)).field) (𝓝 0) (𝓝 (coefficients p.field)) := by
    simpa [Function.comp_def] using ((tipped_cont p).comp (show Continuous (fun t : ℝ => s*t) by fun_prop)).tendsto 0
  obtain ⟨t,ht,ht',hT⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t<0 from self_mem_nhdsWithin).and
    ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t∈U from nhdsWithin_le_nhds hU).and
      ((hc.eventually h').filter_mono nhdsWithin_le_nhds))).exists
  have he' := (p.tipped_stationary (s*t) m).mpr he
  obtain ⟨H,hH,hS,y,⟨hy,hy'⟩,hL⟩ := hT (by rwa [←field_eval])
  have hf := FourCycles.Confinement.periodic_fixed (F:=(p.tipped (s*t)).field) hH hS he'
    (p.tipped (s*t)).hor_T hy hL
  have hx := hUV (show (t,y) ∈ U ×ˢ V from ⟨ht',hy'⟩) ht
  change s*(rayReturn (p.tipped (s*t)).field m y-y)<0 at hx
  rw [hf,sub_self,mul_zero] at hx
  exact lt_irrefl _ hx

end Chambers.Sct

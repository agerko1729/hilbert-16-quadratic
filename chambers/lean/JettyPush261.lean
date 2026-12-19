import LagBarrier261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
theorem back (h:Guard g K) (hd:0<d) (hz:Trajectory (bias g d) z) (hw:0<(z 0).2)
    (ha:affine (z 0)∈closure (Wheel.inner K)) (hh:0<spin (bias g d) (affine (z 0)))
    {t:ℝ} (ht:t<0):affine (z t)∈Wheel.inner K:=by
  rcases h.closure_cases ha with ha|ha
  · exact h.run_bwd hz hd hw ha ht.le
  let p:=affine (z 0)
  have hv:0<wedge (vel (bias g d) p) (vel g p):=by
    rw [bias_spin] at hh
    rw [bias_vel,show wedge (vel g p+d • p) (vel g p)=d*spin g p by simp [spin,wedge];ring]
    exact mul_pos hd hh
  have hd':HasDerivAt (fun u=>affine (z (-u)))
      (-(z 0).2 • vel (bias g d) p) 0:=by
    simpa only [Function.comp_def,neg_one_smul,neg_smul,one_smul] using
      (hz.affine_rate hw.ne').scomp_of_eq 0 (hasDerivAt_neg 0) (neg_zero).symm
  have hk:∀ᶠ u in 𝓝[>] (0:ℝ),affine (z (-u))∈Wheel.inner K:=by
    apply h.curve_future hd'
    · simpa only [neg_zero] using ha
    rw [neg_zero,wedge_scale₂]
    have hn:wedge (vel g p) (vel (bias g d) p)<0:=by
      unfold wedge at hv ⊢;linarith only [hv]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hw) hn
  obtain ⟨u,hu,hu'⟩:=(hk.and (show ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Ioo 0 (-t) from
    Ioo_mem_nhdsGT (neg_pos.mpr ht))).exists
  have hh:=h.run_bwd (hz.shift (-u)) hd (hz.height_pos hw _) (by simpa using hu)
    (show t+u≤0 by linarith [hu'.2])
  simpa only [add_neg_cancel_right] using hh


def plain:Deform:=⟨id,rfl,continuous_id,fun _ h=>h⟩
end Chambers.Jetty
import SkiesWaveDifferentials261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Jet.Patch (line line_zero line_deriv)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem lifts {F:E×ℝ→ℝ} {x:E} {d:ℝ} (h:ContDiffAt ℝ 1 F (x,0))
    (hd:HasDerivAt (fun u:ℝ=>F (x,u)) d 0) (hp:0<d):
    ∀ᶠ z:E×ℝ in 𝓝 (x,0),0<z.2→F (z.1,0)<F z:=by
  have hi:HasDerivAt (fun u:ℝ=>(x,u)) (0,1) 0:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hu:=(h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hi
  have he:fderiv ℝ F (x,0) (0,1)=d:=hu.unique hd
  have ht:Tendsto (fun z:E×ℝ=>(z,(z.1,(0:ℝ)))) (𝓝 (x,0)) (𝓝 ((x,0),(x,0))):=
    (continuous_id.prodMk (continuous_fst.prodMk continuous_const)).tendsto _
  filter_upwards [ht.eventually ((h.hasStrictFDerivAt one_ne_zero).isLittleO.bound (half_pos hp))] with z hz hq
  change ‖F z-F (z.1,0)-fderiv ℝ F (x,0) (z-(z.1,0))‖≤d/2*‖z-(z.1,0)‖ at hz
  rw [show z-(z.1,0)=z.2 • ((0,1):E×ℝ) by ext <;>simp,map_smul,he,norm_smul,
    show ‖((0,1):E×ℝ)‖=1 by simp [Prod.norm_def],smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hq] at hz
  linarith only [(abs_le.mp hz).1,mul_pos hp hq]
theorem drops {F:Box→ℝ} {p:ℝ} {x:Box} {d:ℝ} (h:ContDiffAt ℝ 1 F x)
    (hd:HasDerivAt (F ∘ along p x) d 0) (hp:d<0):
    ∀ᶠ z:Box×ℝ in 𝓝 (x,0),0<z.2→F (line z.1 (drive p x) z.2)<F z.1:=by
  let g:=fun z:Box×ℝ=>line z.1 (drive p x) z.2
  have hg:ContDiff ℝ 1 g:=by unfold g line;fun_prop
  have hv:ContDiffAt ℝ 1 (fun z=> -F (g z)) (x,0):=by
    have he:g (x,0)=x:=line_zero ..
    exact ((he.symm ▸ h).comp (x,0) hg.contDiffAt).neg
  have ht:=lifts hv hd.neg (neg_pos.mpr hp)
  simpa only [g,line_zero,neg_lt_neg_iff] using ht
end Chambers.Skies.Median.Coast.Wave
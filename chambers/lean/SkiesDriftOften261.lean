import SkiesDriftCount261
import NeutralDense261
import ChartRect261
import HyperDense261
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
namespace Chambers.Unfold.Weak
open Chambers.Affine Chart FourCycles.Retention.Horizontal
variable {f:Coeff} {q:Plane} {a:ℝ}
def glide (f:Coeff) (a t:ℝ):Coeff:=Perturb.coefficients (perturb (field f) a t)
theorem glide_zero (f:Coeff) (a:ℝ):glide f a 0=f:=by simp [glide,Perturb.coefficients_field]
theorem glide_cont (f:Coeff) (a:ℝ):Continuous (glide f a):=by
  apply continuous_pi;intro i
  fin_cases i <;>simp [glide,perturb,add,Perturb.coefficients] <;>fun_prop
theorem glide_eq (f:Coeff) (a t:ℝ):field (glide f a t)=perturb (field f) a t:=rfl
theorem countable (hr:Clear (field f) a) (ht:∃p,tr f p≠0):{t|neutral (glide f a t)}.Countable:=by
  have he:∃p,(field f).trace p≠0:=by simpa only [field_trace] using ht
  apply (drift_countable hr he).mono
  intro t hn
  change neutral (glide f a t) at hn
  rw [Return.neutral_iff_return] at hn
  obtain ⟨G,_,_,h,hd⟩:=hn
  change ∃G,(perturb (field f) a t).PeriodicOrbit G ∧ ¬(perturb (field f) a t).hyperbolic G
  rw [←glide_eq]
  exact ⟨G,h.periodic,fun ⟨_,_,h',hn⟩=>hn ((h'.deriv_eq h).trans hd)⟩
theorem often (hr:Clear (field f) a) (ht:∃p,tr f p≠0):∃ᶠ t in 𝓝 (0:ℝ),¬neutral (glide f a t):=by
  have he:∀ᵐ t ∂(volume:Measure ℝ),¬neutral (glide f a t):=by
    rw [ae_iff];simpa using (countable hr ht).measure_zero volume
  have hd:=Measure.dense_of_ae he
  intro hn
  obtain ⟨x,hx,he⟩:=mem_closure_iff_nhds.mp (hd 0) _ hn
  exact hx he
theorem clear (h:Rect f) (hy:q.2≠0) (hz:vel f q=0) (ht:tr f q=0):Clear (field f) q.2:=by
  intro p hp he
  rw [field_eval,h.transverse,hp] at he
  have hv:=congrArg Prod.snd hz
  rw [h.transverse] at hv;change _=(0:ℝ) at hv
  have hc:p=q:=Prod.ext (mul_right_cancel₀ hy (by linarith only [he,hv])) hp
  rw [field_trace,hc,ht]
theorem mixed (f:Coeff) (a t:ℝ):glide f a t 10=f 10:=rfl
theorem raw (f:Coeff) (a t:ℝ):glide f a t 9=f 9:=rfl
theorem still (f:Coeff) (q:Plane) (t:ℝ):vel (glide f q.2 t) q=vel f q ∧ tr (glide f q.2 t) q=tr f q:=by
  constructor
  · rw [←field_eval,glide_eq,on_line (field f) rfl,field_eval]
  rw [←field_trace,glide_eq,trace_fixed,field_trace]
end Chambers.Unfold.Weak
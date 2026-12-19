import PorticoLift261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
def block (x:ℝ):=x^2+x*|x|
lemma block_zero (hx:x≤0):block x=0:=by unfold block;rw [abs_of_nonpos hx];ring
lemma block_pos (hx:0<x):0<block x:=by unfold block;positivity
lemma block_nonneg (x:ℝ):0≤block x:=(le_or_gt x 0).elim (fun h=>(block_zero h).ge) (fun h=>(block_pos h).le)
lemma block_deriv (x:ℝ):HasDerivAt block (2*x+2*|x|) x:=by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [abs_of_neg h,show 2*x+2* -x=0 by ring]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    exact (eventually_lt_nhds h).mono fun _ h=>block_zero h.le
  · simp only [abs_zero,mul_zero,add_zero]
    apply hasDerivAt_iff_tendsto_slope.mpr
    have ht:Tendsto (fun t:ℝ=>t+|t|) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
      have h:Continuous (fun t:ℝ=>t+|t|):=by fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    apply ht.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have hn:t≠0:=ht
    rw [slope_def_field]
    simp only [block,abs_zero,sub_zero]
    field_simp;ring
  have he:HasDerivAt (fun x:ℝ=>2*x^2) (2*x+2*|x|) x:=by
    apply (((hasDerivAt_id' x).fun_pow 2).const_mul 2).congr_deriv
    simp only [abs_of_pos h,Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
  apply he.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds h] with y hy;unfold block;rw [abs_of_pos hy];ring
lemma block_smooth:ContDiff ℝ 1 block:=by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x=>(block_deriv x).differentiableAt,?_⟩
  rw [show deriv block=fun x=>2*x+2*|x| from funext fun x=>(block_deriv x).deriv];fun_prop
end Chambers.Portico

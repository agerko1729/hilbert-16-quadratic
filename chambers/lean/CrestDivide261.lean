import RootDivide261
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Chambers.RootsChart
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "J" => Icc (0:ℝ) 1


variable {f:X×ℝ→ℝ} {z:X×ℝ} {u:ℝ}
theorem cut_one (hf:ContDiffAt ℝ 2 f z) (hg:ContDiffAt ℝ 2 f (z.1,u)):
    ContDiffAt ℝ 1 (cut f (fun _=>u)) z:=by
  let c:=fun _:X=>u
  by_cases he:z.2=u
  swap
  · have hw:cut f c =ᶠ[𝓝 z] fun w=>(f w-f (w.1,u))/(w.2-u):=by
      filter_upwards [continuousAt_snd.eventually_ne he] with w h
      rw [cut,dslope_of_ne _ h,slope_def_field]
    apply ContDiffAt.congr_of_eventuallyEq _ hw
    have ht:ContDiffAt ℝ 1 (fun w:X×ℝ=>f (w.1,u)) z:=
      (hg.of_le (by norm_num)).comp z (contDiffAt_fst.prodMk contDiffAt_const)
    exact ((hf.of_le (by norm_num)).sub ht).div (contDiffAt_snd.sub contDiffAt_const) (sub_ne_zero.mpr he)
  have hz (t:ℝ):segment c (z,t)=z:=by simp [segment,c,←he]
  have hs (t:ℝ):ContDiffAt ℝ 1 (segment c) (z,t):=by unfold segment c;fun_prop
  have hm:∀ᶠ w in 𝓝 z, ∀ t∈J,ContDiffAt ℝ 1 f (segment c (w,t)):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact (hs t).continuousAt.eventually (by rw [hz];exact (hf.of_le (by norm_num)).eventually (by simp))
  have heq:cut f c =ᶠ[𝓝 z] integral (slopeOf f ∘ segment c):=hm.mono fun _ h=>cut_int h
  apply ContDiffAt.congr_of_eventuallyEq _ heq
  apply smooth_int (k:=1)
  intro t _
  have h₀:ContDiffAt ℝ ((1:ℕ)+1) f (segment c (z,t)):=by rw [hz];norm_num;exact hf
  exact (slope_smooth (n:=1) h₀).comp _ (hs t)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem uncut (f:X×ℝ→ℝ) (z:X×ℝ) (u:ℝ):
    f z=f (z.1,u)+(z.2-u)*cut f (fun _=>u) z:=by
  by_cases h:z.2=u
  · rw [←h,sub_self,zero_mul,add_zero]
  rw [cut,dslope_of_ne _ h,slope_def_field,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
  ring
end Chambers.RootsChart
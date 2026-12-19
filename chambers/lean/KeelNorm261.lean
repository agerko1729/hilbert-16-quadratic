import KeelSafe261
import StrandKey261

/-! A strict decrease of the trace margin
    decreases normalized displacement on
    every sufficiently small ray. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {d:Site} {G:Node→ℝ}
theorem descend (h:AnalyticAt ℝ G (x,v)) (he:deriv (fun t=>G (x,line d (v,t))) 0<0):
    ∀ᶠ z:Node×ℝ in 𝓝 ((x,v),0),0<z.2 → G (z.1.1,line d (z.1.2,z.2))<G z.1:=by
  have hs:AnalyticAt ℝ (shift d) ((x,v),0):=by apply ContDiffAt.analyticAt;unfold shift;fun_prop
  have hi:AnalyticAt ℝ G (shift d ((x,v),0)):=by rw [no_shift];exact h
  have hh:0<deriv (fun t=> -G (shift d ((x,v),t))) 0:=by simp only [shift_eq];simpa only [line,deriv.fun_neg] using neg_pos.mpr he
  filter_upwards [gains ((hi.comp hs).neg) hh] with z hz ht
  simpa only [Pi.neg_apply,comp_apply,no_shift,shift_eq,line,zero_smul,add_zero,Prod.mk.eta,neg_lt_neg_iff] using hz ht

namespace Norm
open Fade (axis tone)
open Shoal.Patch (Book base form args J hasTrace)
def map (z:Node):Book:=((base z.2,z.1),marginA z.2)
variable (k:Peak v a) (hq:Fade.Quint v) (H:Signed (decode v).field (a v))
def g:=Shoal.Patch.gap H ∘ map
include k hq
theorem vanishes:marginA v=0:=(Shoal.proper k.well k.excess hq).1.root
theorem start:map (0,v)=Shoal.Patch.zero v:=by simp [map,Shoal.Patch.zero,vanishes k hq]
omit hq in
theorem reg:AnalyticAt ℝ map (0,v):=by
  refine AnalyticAt.prod ?_ ((smooth_margin k.well.mode).comp (f:=Prod.snd) (x:=((0,v):Node)) analyticAt_snd)
  apply ContDiffAt.analyticAt;unfold base axis;fun_prop
theorem tends:Tendsto map (𝓝 (0,v)) (𝓝 (Shoal.Patch.zero v)):=by simpa only [start k hq] using (reg k).continuousAt.tendsto
theorem analytic:AnalyticAt ℝ (g H) (0,v):=by
  have hi:=Signed.gap_analytic H
  rw [←Shoal.Patch.at_args k hq] at hi
  have hg:=hi.comp (Shoal.Patch.args_reg k hq)
  rw [←start k hq] at hg
  exact hg.comp (reg k)
theorem physical:∀ᶠ z:Node in 𝓝 (0,v),0<z.1 → D a z=z.1*g H z:=by
  filter_upwards [(tends k hq).eventually (Shoal.Patch.phys k hq H),continuousAt_snd.eventually (range_near k.well.mode)] with z hz hr hp
  have h:form (map z)=z.2:=by
    unfold map marginA;rw [←Fade.tone_eq hr.2.2.1 hr.1]
    simp [form,base,Fade.paint,tone,axis]
  simpa only [h,show (map z).1.2=z.1 from rfl,Prod.mk.eta,g,comp_apply] using hz hp

theorem lower (hd:fderiv ℝ marginA v d<0):deriv (fun t=>g H (0,line d (v,t))) 0<0:=by
  let L(t:ℝ):=line d (v,t)
  let S(t:ℝ):=map (0,L t)
  have he:L 0=v:=(line_move v d).home
  have hu:S 0=Shoal.Patch.zero v:=by unfold S;rw [he,start k hq]
  have hh:HasDerivAt (fun t=>marginA (L t)) (fderiv ℝ marginA v d) 0:=
    (smooth_margin k.well.mode).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (linear v d) he.symm
  have hs:DifferentiableAt ℝ S 0:=by
    have ht:DifferentiableAt ℝ map (0,L 0):=by rw [he];exact (reg k).differentiableAt
    exact ht.comp 0 ((differentiableAt_const (0:ℝ)).prodMk (linear v d).differentiableAt)
  have hj:DifferentiableAt ℝ (J H) (S 0):=by rw [hu];exact (Shoal.Patch.J_reg k hq H 1).differentiableAt (by decide)
  have ht:Tendsto S (𝓝 0) (𝓝 (Shoal.Patch.zero v)):=by simpa only [hu] using hs.continuousAt.tendsto
  have hb:(fun t=>g H (0,L t)) =ᶠ[𝓝 0] (fun t=>marginA (L t)*J H (S t)):=by
    filter_upwards [ht.eventually (Shoal.Patch.factor k hq H)] with t ht
    change g H (0,L t)=marginA (L t)*J H (S t)+(0:ℝ)^2*_ at ht
    simpa only [zero_pow (by norm_num:2≠0),zero_mul,add_zero] using ht
  have h:=((hh.fun_mul (hj.comp 0 hs).hasDerivAt).congr_of_eventuallyEq hb).deriv
  simp only [comp_apply,he,hu,vanishes k hq,zero_mul,add_zero] at h
  exact h.trans_lt (mul_neg_of_neg_of_pos hd (Shoal.Patch.margin k hq H))
end Norm
end Chambers.Sct.Jump.Shoal.Keel
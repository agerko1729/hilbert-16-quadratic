import ReefRate261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
abbrev Key:=Space×(ℝ×ℝ)×ℝ
def point (z:Space):Key:=(z,(0,0),0)
def start (z:Space):Key×ℝ:=(point z,0)
abbrev rod (w:Key):=w.2.1.1
abbrev bias (w:Key):=w.2.1.2
abbrev gain (w:Key):=w.2.2
def lift (v:Key×ℝ):Arg:=(((v.1.1,v.2),rod v.1),rod v.1^2*bias v.1)
def problem (H:Guide z) (w:Key×ℝ):=pitch (gap H) (lift w)+bias w.1-gain w.1
theorem lift_reg:ContDiff ℝ ω lift:=by unfold lift;fun_prop
theorem lift_eq (t:ℝ):lift (point z,t)=line z t:=by simp [lift,line,point,rod,bias]
theorem begin:lift (start z)=center z:=lift_eq 0
theorem problem_eq (H:Guide z) (t:ℝ):problem H (point z,t)=pitch (gap H) (line z t):=by
  rw [problem,lift_eq];simp [point,bias,gain]
structure Solve (H:Guide z) where
  e:Key→ℝ
  value:e (point z)=0
  reg:ContDiffAt ℝ 1 e (point z)
  test:∀ᶠ w in 𝓝 (point z),problem H (w,e w)=0
  unique:∀ᶠ w in 𝓝 (start z),problem H w=0 → e w.1=w.2
theorem solve (h:Home z) (ha:Away z) (H:Guide z):Nonempty (Solve H):=by
  have hc:ContDiffAt ℝ 1 (problem H) (start z):=by
    have hu:=tune_reg h H
    rw [←begin] at hu
    exact ((hu.comp _ (lift_reg.of_le le_top).contDiffAt).add
      (show ContDiffAt ℝ 1 (fun w:Key×ℝ=>bias w.1) _ by fun_prop)).sub
      (show ContDiffAt ℝ 1 (fun w:Key×ℝ=>gain w.1) _ by fun_prop)
  have hp:deriv (fun t=>problem H (point z,t)) 0≠0:=by
    simp_rw [problem_eq];exact advance h ha H
  have hz:problem H (start z)=0:=(problem_eq H _).trans (base h ha H)
  have hd:HasDerivAt (fun t=>problem H (point z,t)) (fderiv ℝ (problem H) (start z) (0,1)) 0:=
    (hc.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ (point z)).prodMk (hasDerivAt_id' _))
  rw [hd.deriv] at hp
  have hi:(fderiv ℝ (problem H) (start z) ∘L .inr ℝ Key ℝ).IsInvertible:=by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hp),?_⟩
    ext;simp
  have hn:(1 : WithTop ℕ∞)≠0:=by norm_num
  refine ⟨⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi,?_,?_⟩⟩
  · filter_upwards [hc.eventually_apply_implicitFunction hn hi] with w hw
    exact hw.trans (hz)
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hi] with w hw he
  exact hw.mp (he.trans (hz).symm)
end Lens
end Chambers.Rock.Reef
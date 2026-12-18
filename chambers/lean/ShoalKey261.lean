import ShoalMargin261
/-! Use radius, trace margin divided by squared
    radius, and signed return divided by cubed
    radius as coordinates together with q,C,A.
    The first-focus parameter is determined uniquely. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)

open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Patch
open RootsChart (coeff cut Smooth cut_smooth)
abbrev Key:=Space×Space
def floor (z:Space):Key:=(z,0)
def locus (v:Site):=floor (axis v)
def rod (z:Key):=z.2.1.1
def bias (z:Key):=z.2.1.2
def gain (z:Key):=z.2.2
def put (w:Key×ℝ):Book:=(((w.1.1,w.2),rod w.1),rod w.1^2*bias w.1)
def tip (v:Site):Key×ℝ:=(locus v,v.2.2.1)
theorem place (v:Site):put (tip v)=zero v:=by simp [put,tip,locus,floor,rod,bias,zero,base]
theorem put_reg:ContDiff ℝ 1 put:=by unfold put rod bias;fun_prop
variable (k:Peak v a) (hq:Quint v) (H:Signed (decode v).field (a v))
def problem (w:Key×ℝ):=W H (put w).1+bias w.1*J H (put w)-gain w.1
theorem problem_axis (e:ℝ):problem H (locus v,e)=W H ((axis v,e),0):=by
  simp [problem,put,locus,floor,rod,bias,gain]
include k hq
theorem problem_zero:problem H (tip v)=0:=by rw [tip,problem_axis];exact W_base k hq H
theorem problem_reg:ContDiffAt ℝ 1 (problem H) (tip v):=by
  have h₁:ContDiffAt ℝ 1 (W H) (put (tip v)).1:=by rw [place];exact W_reg k hq H 1
  have h₂:ContDiffAt ℝ 1 (J H) (put (tip v)):=by rw [place];exact J_reg k hq H 1
  have hc:ContDiffAt ℝ 1 (fun z:Key×ℝ=>bias z.1) (tip v):=by unfold bias;fun_prop
  have hd:ContDiffAt ℝ 1 (fun z:Key×ℝ=>gain z.1) (tip v):=by unfold gain;fun_prop
  exact ((h₁.comp (f:=fun w=>(put w).1) _ put_reg.contDiffAt.fst).add (hc.mul (h₂.comp _ put_reg.contDiffAt))).sub hd
omit k hq
structure Solve where
  e:Key→ℝ
  value:e (locus v)=v.2.2.1
  reg:ContDiffAt ℝ 1 e (locus v)
  test:∀ᶠ z in 𝓝 (locus v),problem H (z,e z)=0
  unique:∀ᶠ w in 𝓝 (tip v),problem H w=0 → e w.1=w.2
include k hq in
theorem solve:Nonempty (Solve H):=by
  have hc:=problem_reg k hq H
  have hp:0<deriv (fun e=>problem H (locus v,e)) v.2.2.1:=by
    simp_rw [problem_axis];exact slope k hq H
  have hd:HasDerivAt (fun e=>problem H (locus v,e)) (fderiv ℝ (problem H) (tip v) (0,1)) v.2.2.1:=
    (hc.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ (locus v)).prodMk (hasDerivAt_id' _))
  rw [hd.deriv] at hp
  have hi:(fderiv ℝ (problem H) (tip v) ∘L .inr ℝ Key ℝ).IsInvertible:=by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hp.ne'),?_⟩
    ext;simp
  have hn:(1 : WithTop ℕ∞)≠0:=by norm_num
  refine ⟨⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi,?_,?_⟩⟩
  · filter_upwards [hc.eventually_apply_implicitFunction hn hi] with w hw
    exact hw.trans (problem_zero k hq H)
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hi] with w hw h
  exact hw.mp (h.trans (problem_zero k hq H).symm)

namespace Solve
variable {H} (s:Solve H)
def chart (z:Key):=put (z,s.e z)
def map (z:Key):=form (s.chart z)
theorem base_chart:s.chart (locus v)=zero v:=by rw [chart,s.value];exact place _
theorem chart_reg:ContDiffAt ℝ 1 s.chart (locus v):=put_reg.contDiffAt.comp _ (contDiffAt_id.prodMk s.reg)
theorem chart_tends:Tendsto s.chart (𝓝 (locus v)) (𝓝 (zero v)):=by simpa only [s.base_chart] using s.chart_reg.continuousAt.tendsto
include k hq
theorem base_map:s.map (locus v)=v:=by rw [map,s.base_chart,at_base k hq]
omit hq in
theorem map_reg:ContDiffAt ℝ 1 s.map (locus v):=by
  have he:ContDiffAt ℝ 1 form (s.chart (locus v)):=by rw [s.base_chart];exact (form_reg k).contDiffAt
  exact he.comp _ s.chart_reg
theorem upto:Tendsto s.map (𝓝 (locus v)) (𝓝 v):=(tends k hq).comp s.chart_tends
theorem signed:∀ᶠ z in 𝓝 (locus v),0<rod z → D a (rod z,s.map z)=rod z^3*gain z:=by
  filter_upwards [s.chart_tends.eventually (factor k hq H),s.chart_tends.eventually (phys k hq H),
    s.test] with z hf hg hs he
  change W H (s.chart z).1+bias z*J H (s.chart z)-gain z=0 at hs
  have hh:=hg he
  rw [hf] at hh
  change D a (rod z,s.map z)=rod z*(rod z^2*bias z*J H (s.chart z)+rod z^2*W H (s.chart z).1) at hh
  rw [hh];linear_combination rod z^3*hs
end Solve
end Patch

end Chambers.Sct.Jump.Shoal

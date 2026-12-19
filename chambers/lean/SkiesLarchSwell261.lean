import SkiesLarchFloats261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

namespace Dent
open Bautin.Sky (Flight)
open Dune.Course (Lift)
def cuff (z:ℝ):=z*max z 0
theorem cuff_D (z:ℝ):HasDerivAt cuff (2*max z 0) z:=by
  rcases lt_trichotomy z 0 with e|rfl|e
  · have hh:cuff=ᶠ[𝓝 z] (fun _=>0):=by
      filter_upwards [Iio_mem_nhds e] with x hx
      change x<0 at hx; simp [cuff,max_eq_right hx.le]
    rw [hh.hasDerivAt_iff,max_eq_right e.le,mul_zero];exact hasDerivAt_const ..
  · rw [hasDerivAt_iff_tendsto_slope]
    have hh:slope cuff 0=(fun z=>max z 0):=by
      funext x;rw [slope_def_field];by_cases he:x=0 <;> simp [cuff,he]
    rw [hh]
    have ha:Continuous (fun z:ℝ=>max z 0):=by fun_prop
    simpa using (ha.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have hh:cuff=ᶠ[𝓝 z] (fun u=>u*u):=by
    filter_upwards [Ioi_mem_nhds e] with x hx
    change 0<x at hx;simp [cuff,max_eq_left hx.le]
  rw [hh.hasDerivAt_iff,max_eq_left e.le]
  apply ((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_deriv;ring
def width (a y:ℝ):=(a/2)^2-(y-a)^2
def cut (a y:ℝ):=(a-y)*cuff (width a y)
def lip (a y:ℝ):=y*max (width a y) 0*(4*(a-y)^2-width a y)
def arc (a:ℝ):=Icc (a/2) (2*a)
theorem shut {a:ℝ} (ha:0<a) (hy:y∉arc a):cut a y=0∧lip a y=0:=by
  have hd:width a y≤0:=by
    unfold width
    rw [arc,mem_Icc,not_and_or,not_le,not_le] at hy
    rcases hy with h|h <;>nlinarith
  simp [cut,lip,cuff,max_eq_right hd]
def swell (u:Flight p) (ha:0<p.A):Lift u where
  f:=cut p.A
  g:=lip p.A
  slope:=by
    intro y hy
    have ht:= (hasDerivAt_const y ((p.A/2)^2)).fun_sub (((hasDerivAt_id' y).sub_const p.A).pow 2)
    apply (((hasDerivAt_const y p.A).fun_sub (hasDerivAt_id' y)).fun_mul ((cuff_D _).comp y ht)).congr_deriv
    simp only [lip,cuff,width,comp_apply,Pi.pow_apply];field_simp;ring
  bounded:=by
    let F:=fun y=>max |(1+y)*cut p.A y| |(1+y)*lip p.A y|
    have hf:Continuous F:=by unfold F cut lip cuff width;fun_prop
    obtain ⟨M,hM⟩:=(show IsCompact (arc p.A) from isCompact_Icc).bddAbove_image hf.continuousOn
    refine ⟨max M 0,fun y _=>?_⟩
    by_cases h:y∈arc p.A
    · exact max_le_iff.mp ((hM ⟨y,h,rfl⟩).trans (le_max_left _ _))
    simp [(shut ha h).1,(shut ha h).2]
end Dent
end Chambers.Skies.Median.Haven.Larch
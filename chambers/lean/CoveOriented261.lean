import CoveArc261

/-! The mechanical coordinates reverse orientation.
    The resulting determinant converts the sign of
    the transverse mechanical pressure to physical height. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane}
def dx (b s:Plane):=(r b*(s.1/W b)-M b*(s.2/P b))/L b
def dy (b s:Plane):=(s.1/W b+r b*(s.2/P b))/L b
def tangentMap (b m s:Plane):Plane:=((a b*dy b s*(1-coordX b m)+a b*coordY b m*dx b s)/(1-coordX b m)^2,
    K b*dx b s/(1-coordX b m)^2)
def jac (b m:Plane):=a b*K b/((1-coordX b m)^3*L b*W b*P b)
def detP (s t:Plane):=s.1*t.2-s.2*t.1
namespace Chart
variable (h:Chart b) (hm:coordX b m<1)
include h hm
theorem action (s:Plane):fderiv ℝ transform (b,m) (0,s)=tangentMap b m s:=by
  let f(t:ℝ):=m+t • s
  have h₀:f 0=m:=by simp [f]
  have hf:HasDerivAt f s 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const s).const_add m
  have hx:HasDerivAt (fun t=>(f t).1) s.1 0:=hf.fst
  have hy:HasDerivAt (fun t=>(f t).2) s.2 0:=hf.snd
  have hu:HasDerivAt (U b ∘ f) (s.1/W b) 0:=(hx.add_const _).div_const _
  have hv:HasDerivAt (V b ∘ f) (s.2/P b) 0:=(hy.sub_const _).div_const _
  have hx:HasDerivAt (coordX b ∘ f) (dx b s) 0:=((hu.const_mul _).fun_sub (hv.const_mul _)).div_const _
  have hy:HasDerivAt (coordY b ∘ f) (dy b s) 0:=(hu.fun_add (hv.const_mul _)).div_const _
  have hn:1-(coordX b ∘ f) 0≠0:=by rw [comp_apply,h₀];exact (sub_pos.mpr hm).ne'
  have hf:=((h.smooth hm).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 b).prodMk hf) (by rw [h₀])
  have hz:=((hy.const_mul (a b)).fun_div (hx.const_sub 1) hn).prodMk
    ((hasDerivAt_const (0:ℝ) (K b)).fun_div (hx.const_sub 1) hn)
  rw [hf.unique hz]
  unfold tangentMap
  simp only [comp_apply,h₀]
  ext <;>dsimp only <;>ring
theorem reversed (s t:Plane):detP (tangentMap b m s) (tangentMap b m t)= -jac b m*detP s t:=by
  have hz:=sub_pos.mpr hm
  have hn:=h.1.scale
  have hw:=h.wp
  have hp:=h.pp
  unfold detP tangentMap dx dy jac;dsimp only
  field_simp
  rw [←h.determinant];ring
theorem jac_pos:0<jac b m:=div_pos (mul_pos h.ap h.kp)
  (mul_pos (mul_pos (mul_pos (pow_pos (sub_pos.mpr hm) _) h.1.scale) h.wp) h.pp)
end Chart

theorem velocity (c:Link b) (h:Chart b) (t:ℝ):
    tangentMap b (c.z t) ((plan b).field.eval (c.z t))=
      (pace c t*left b (c.z t),pace c t*right b (c.z t)):=by
  have hs:=xsmall c h t
  rw [←h.action hs]
  have hf:= ((h.smooth hs).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const t b).prodMk (c.ode t)) rfl
  exact hf.unique ((rates c h t).1.prodMk (rates c h t).2)
end Chambers.Sct.Jump.Shoal.Cove

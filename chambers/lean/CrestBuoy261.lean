import CrestBase261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}
variable {W:Plane→ℝ}
variable {b:ℝ→ℝ}
open Bautin (model)
variable {A B:ℝ→ℝ} {u y t:ℝ}
open Ascend (Base vertex)
open Ascend.Basin (Mark)
open Ascend.Basin.Vale (Pin wind straight steering)
variable {d:Base} {a:Patch→Plane} {i:ℝ}
open Ascend.Basin.Vale (press)
open FourCycles.Variation (b₀ Y lam)

def buoy (p:Params):=(FourCycles.Variation.B p).eval
theorem buoy_reg (p:Params):ContDiff ℝ 2 (buoy p):=by unfold buoy FourCycles.Poly.eval;fun_prop
theorem buoy_rate (p:Params) (z v:Plane):fderiv ℝ (buoy p) z v=
    v.1*(FourCycles.Variation.B p).dx z + v.2*(FourCycles.Variation.B p).dy z:=by
  let x:=fun t:ℝ=>z+t • v
  have he:x 0=z:=by simp [x]
  have hv:HasDerivAt x v 0:=by simpa [x] using! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have ht:=((buoy_reg p).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv he.symm
  have hx:HasDerivAt (fun t=>(x t).1) v.1 0:=hv.fst
  have hy:HasDerivAt (fun t=>(x t).2) v.2 0:=hv.snd
  let g:=fun w:Plane=>w.1*w.2+p.C*w.2^2+p.q*p.t*w.1+lam p*w.2+(1+p.q)*p.t^2
  have hg:buoy p=g:=by funext w;simp [g,buoy,FourCycles.Variation.B,FourCycles.Poly.eval]
  change HasDerivAt (buoy p ∘ x) _ 0 at ht
  have hu:=(((hx.fun_mul hy).fun_add ((hy.fun_pow 2).const_mul p.C)).fun_add
    (hx.const_mul (p.q*p.t))).fun_add (hy.const_mul (lam p))
  have h:=hu.add_const ((1+p.q)*p.t^2)
  change HasDerivAt (g ∘ x) _ 0 at h
  rw [←hg] at h
  rw [ht.unique h];simp [he,FourCycles.Variation.B,FourCycles.Poly.dx,FourCycles.Poly.dy];ring

theorem buoy_eq (h:Mark p) (z:Plane):wedge (Y p z) (p.field.eval z)=
    op (model p) (buoy p) z+b₀ p*(p.field.eval z).2:=by
  have ht:=FourCycles.Variation.determinant p h.toArea.pos.ne' h.bank.ne' z
  rw [h.flat] at ht
  have hv:vel (model p) z=p.field.eval z:=(field_eval ..).symm
  have he:tr (model p) z=p.field.trace z:=(field_trace ..).symm
  rw [op,hv,he,buoy_rate]
  unfold wedge buoy
  simp only [zero_div,zero_mul,sub_zero] at ht
  linarith only [ht]
theorem buoy_zero (h:Mark p) (ht:Tip p s):buoy p s=0:=by
  have hv:vel (model p) s=0:=(field_eval ..).symm.trans ht.2.1
  have hu:0<tr (model p) s:=((up_trace h.toArea ht.2.1 (h.toArea.pos.trans ht.1)).mpr ht.1).trans_eq (field_trace (model p) s)
  have he:=buoy_eq h s
  simp [wedge,ht.2.1,op,hv,hu.ne'] at he
  exact he

theorem wind_delta (h:Mark p) (hi:0 ≤ i) (z:Plane):delta p (wind p i) z=
    -(Y p z)+(1+p.A)⁻¹ • ((2:ℝ) • vel (model p) z - act (jac (model p) z) z)+
    (b₀ p+press p i*(z.2 + i),0):=by
  have ha:=h.toArea.pos
  have hv:1+2*p.q≠0:=h.bank.ne'
  have hw:(wind p i).2.2= -(p.direction.j-b₀ p)+press p i* i:=by
    simp only [wind,Ascend.Shelf.rate,press,Bautin.Sky.Press.V];field_simp;ring
  unfold delta; rw [hw]
  apply Prod.ext <;>simp [wind,Params.direction,Params.k,Y,model,vel,hom,jac,act,Params.t] <;>field_simp <;>ring
end Transfer
end Chambers.Crest
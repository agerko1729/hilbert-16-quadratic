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

def heart (a:Patch→Plane) (v:Patch):=central (form v) (a v)
def slopeK (a:Patch→Plane) (p:Params) (d:Base):=fderiv ℝ (heart a) (code p) (0,d)
def speedM (a:Patch→Plane) (p:Params) (d:Base):=fderiv ℝ a (code p) (0,d)
theorem heart_eq (h:Pin p m a):heart a (code p)=central p m:=by rw [heart,h.point];rfl
theorem heart_reg (h:Pin p m a):ContDiffAt ℝ 2 (heart a) (code p):=by
  have hm:ContDiff ℝ 2 mid:=by
    unfold mid Ascend.Basin.Turn.central form
    apply contDiff_pi.mpr;intro i;fin_cases i <;> simp <;>fun_prop
  exact hm.contDiffAt.comp (code p) (contDiffAt_id.prodMk h.smooth.contDiffAt)

def evalAt (x:Plane):Coeff→L[ℝ] Plane where
  toFun f:=vel f x
  map_add' f g:=by apply Prod.ext <;>simp [vel,hom] <;>ring
  map_smul' t f:=by apply Prod.ext <;>simp [vel,hom] <;>ring
  cont:=by unfold vel hom;fun_prop
def line (p:Params) (d:Base) (t:ℝ):Patch:=code p+t • (0,d)
theorem line_zero (p:Params) (d:Base):line p d 0=code p:=by simp [line]
theorem line_rate (p:Params) (d:Base):HasDerivAt (line p d) (0,d) 0:=by
  simpa only [line,one_smul] using! ((hasDerivAt_id (0:ℝ)).smul_const ((0,d):Patch)).const_add (code p)
theorem line_vel (p:Params) (d:Base) (t:ℝ) (x:Plane):
    (form (line p d t)).field.eval x=p.field.eval x+t • delta p d x:=by
  rw [(form _).field_eval,p.field_eval]
  apply Prod.ext <;>simp [form,line,code,Ascend.base,delta,Params.t,div_eq_mul_inv] <;>ring
theorem shift_jac (p:Params) (m x:Plane):jac (model p) (x+m)=jac (central p m) x:=by
  ext <;>simp [jac,Ascend.Basin.Turn.central,model] <;>ring
theorem slope_vel (h:Pin p m a) (d:Base) (x:Plane):vel (slopeK a p d) x=
    delta p d (x+m)+act (jac (central p m) x) (speedM a p d):=by
  let v:=line p d
  have hd:=line_rate p d
  have he:=line_zero p d
  let z:=fun t=>x+a (v t)
  have h₀:z 0=x+m:=by simp only [z,v,he,h.point]
  have hz:HasDerivAt z (speedM a p d) 0:=
    (h.smooth.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd he.symm).const_add x
  have hg:=((heart_reg h).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd he.symm
  have hv:HasDerivAt (fun t=>vel (heart a (v t)) x) (vel (slopeK a p d) x) 0:=
    (evalAt x).hasFDerivAt.comp_hasDerivAt 0 hg
  have hh:(fun t=>vel (heart a (v t)) x) =ᶠ[𝓝 0] fun t=>vel (model p) (z t)+t • delta p d (z t):=by
    have htrue:=h.trueAt
    rw [←he] at htrue
    filter_upwards [hd.continuousAt.eventually htrue] with t ht
    have hw:=centered ht (z t)
    rw [show z t-a (v t)=x from add_sub_cancel_right ..,field_eval,line_vel] at hw
    rw [←field_eval (model p)];exact hw
  have hc:DifferentiableAt ℝ (delta p d) (z 0):=by unfold delta;fun_prop
  have hw:HasDerivAt (fun t:ℝ=>t • delta p d (z t)) (delta p d (x+m)) 0:=by
    simpa [h₀] using! (hasDerivAt_id (0:ℝ)).smul (hc.hasFDerivAt.comp_hasDerivAt 0 hz)
  have hh':=hv.unique (((Binest.vel_rate (model p) hz).add hw).congr_of_eventuallyEq hh)
  rw [h₀,shift_jac] at hh'
  exact hh'.trans (add_comm ..)
end Transfer
end Chambers.Crest
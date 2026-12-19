import AscendDuneKnitSolve261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Knit
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth coeff)
open FlatSheet (divided)
variable {L R:ℝ}

variable {Y:Row→ℝ} {q:Key} {r:ℝ}

def rail (Y:Row→ℝ) (u:Row):=2*Y u + u.2*fderiv ℝ Y u (0,1)
theorem rail_reg (h:ContDiffAt ℝ 2 Y (q,0)):ContDiffAt ℝ 1 (rail Y) (q,0):=by
  have hg:ContDiffAt ℝ 1 (fun u=>fderiv ℝ Y u (0,1)) (q,0):=
    (h.fderiv_right (by decide)).clm_apply contDiffAt_const
  have hu:ContDiffAt ℝ 1 Y (q,0):=h.of_le (by decide)
  unfold rail;fun_prop
theorem raise_deriv (h:DifferentiableAt ℝ Y (q,r)):
    HasDerivAt (fun x=>raise Y (q,x)) (r*rail Y (q,r)) r:=by
  have hg:=h.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r q).prodMk (hasDerivAt_id' r))
  apply (((hasDerivAt_id' r).fun_pow 2).mul hg).congr_deriv
  unfold rail;dsimp;ring
def shift (w:Row) (t:ℝ):Row:=(tilt w.1 t,w.2)
def needle:Row:=((0,0,1),0)
theorem shift_D (w:Row) (t:ℝ):HasDerivAt (shift w) needle t:=
  ((hasDerivAt_const t w.1.1).prodMk ((hasDerivAt_const t w.1.2.1).prodMk
    ((hasDerivAt_id' t).const_add w.1.2.2))).prodMk (hasDerivAt_const t w.2)
@[simp] theorem shift_zero (w:Row):shift w 0=w:=by simp [shift]
theorem needle_D (w:Row) (t:ℝ) (h:DifferentiableAt ℝ Y (shift w t)):
    HasDerivAt (fun t=>Y (shift w t)) (fderiv ℝ Y (shift w t) needle) t:=
  h.hasFDerivAt.comp_hasDerivAt t (shift_D w t)

theorem rising (h:ContDiffAt ℝ 2 Y (q,0)) (he:0<deriv (fun t=>Y (tilt q t,0)) 0):
    ∀ᶠw in 𝓝 (q,(0:ℝ)),0<fderiv ℝ (rail Y) w needle ∧ DifferentiableAt ℝ (rail Y) w ∧ DifferentiableAt ℝ Y w:=by
  have hg:=rail_reg h
  have hu:0<fderiv ℝ (rail Y) (q,0) needle:=by
    have hh:=needle_D (Y:=rail Y) (q,0) 0 (by rw [shift_zero];exact hg.differentiableAt one_ne_zero)
    rw [shift_zero] at hh
    rw [←hh.deriv]
    have hm:(fun t=>rail Y (shift (q,0) t))=(fun t=>2*Y (tilt q t,0)):=by funext t;simp [rail,shift]
    rw [hm,deriv_const_mul_field];positivity
  have hv:ContinuousAt (fun w=>fderiv ℝ (rail Y) w needle) (q,0):=
    (hg.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  filter_upwards [hv.eventually_mem (Ioi_mem_nhds hu),hg.eventually (by simp),h.eventually (by simp)] with w hv hu hh
  exact ⟨hv,hu.differentiableAt one_ne_zero,hh.differentiableAt (by decide)⟩

variable {F:Vars→ℝ} {v:Vars}
def unroll (v:Vars) (t:ℝ):Vars:=((v.1.1,t),v.2)
theorem unroll_D (v:Vars):HasDerivAt (unroll v) ((0,1),0) v.1.2:=
  ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _)
theorem matching (hi:DifferentiableAt ℝ Y v.1) (hg:DifferentiableAt ℝ F v)
    (hs:∀ᶠw in 𝓝 v.1,F (w,raise Y w)=0) (he:raise Y v.1=v.2):
    HasDerivAt (fun r=>F (unroll v r)) (-dh F v*(v.1.2*rail Y v.1)) v.1.2:=by
  have hA:HasDerivAt (fun x=>(v.1.1,x)) (0,1) v.1.2:=(hasDerivAt_const ..).prodMk (hasDerivAt_id' _)
  have hB:=hg.hasFDerivAt.comp_hasDerivAt_of_eq v.1.2 (hA.prodMk (raise_deriv hi)) (by simp only [he])
  have h₀:(fun x=>F ((v.1.1,x),raise Y (v.1.1,x)))=ᶠ[𝓝 v.1.2](fun _=>0):=hA.continuousAt.eventually hs
  have hC:=hB.unique ((hasDerivAt_const v.1.2 0).congr_of_eventuallyEq h₀)
  rw [show (((0,1),v.1.2*rail Y v.1):Vars)=((0,1),0)+(v.1.2*rail Y v.1) • ((0,1):Vars) by simp,
    map_add,map_smul,smul_eq_mul] at hC
  apply (hg.hasFDerivAt.comp_hasDerivAt v.1.2 (unroll_D v)).congr_deriv
  unfold dh;linarith only [hC]
end Knit
end Arch

end Chambers.Ascend.Dune

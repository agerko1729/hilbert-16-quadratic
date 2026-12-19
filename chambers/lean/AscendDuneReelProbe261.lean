import AscendDuneReelJet261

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

namespace Reel
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth)
open Knit (frame origin stem key put frame_origin frame_reg put_stem Vars M W D Row Key W_coeff W_smooth M_smooth yard)
local notation "DN" => Knit.D
local notation "origin" => Knit.origin
variable {L R:ℝ}
open FourCycles.Focus.General (D4 mode F4 F6)
namespace Design
variable (a:Design p) (H:Signed (field (model p)) (vertex p))

def pressure (u:Key):=Shelf.grade (base u)
def fact (u:Key):=
  let w:=omega (base u)
  2*Real.pi/w*(w/w^2)*((base u).A/(w^3*8))/M (a.gap H) (origin u)
theorem pressure_eq (a:Design p) : pressure (stem p)=Ascend.score p:=by
  unfold pressure base; rw [put_stem a.weak.rest,Shelf.recover,a.weak.rest.grade]
theorem root_eq (a:Design p):base (stem p)=p:=by rw [base,put_stem a.weak.rest,Shelf.recover]
theorem fact_pos:0<a.fact H (stem p):=by
  have hh:=a.weak.rest.freq_pos
  have hm:=a.margin H
  have hp:=a.weak.pos
  simp only [fact,a.root_eq];positivity
theorem fact_reg:DifferentiableAt ℝ (a.fact H) (stem p):=by
  have hm:=a.margin H
  have hw:0<omega (base (stem p)):=by rw [a.root_eq];exact a.weak.rest.freq_pos
  have h₁:0<(stem p).1.1:=a.weak.left
  have hX:DifferentiableAt ℝ (fun w:Key=>omega (base w)) (stem p):=by
    have he:(base (stem p)).field.det (vertex (base (stem p)))≠0:=by
      rw [a.root_eq];exact a.weak.rest.positive.ne'
    have hd:DifferentiableAt ℝ (fun w:Key=>(base w).field.det (vertex (base w))) (stem p):=by
      simp only [base,Shelf.form,put,Params.field,FourCycles.Field.det,FourCycles.Poly.dx,FourCycles.Poly.dy,vertex,Params.t]
      fun_prop (disch:=positivity)
    exact hd.sqrt he
  have hg:=((M_smooth (a.smooth H) 1).differentiableAt one_ne_zero).comp (stem p)
    (show DifferentiableAt ℝ Knit.origin (stem p) by unfold Knit.origin;fun_prop)
  have ha:DifferentiableAt ℝ (fun w:Key=>(base w).A) (stem p):=by change DifferentiableAt ℝ (fun w:Key=>w.2.1) _;fun_prop
  unfold fact
  have hp:DifferentiableAt ℝ (fun _:Key=>2*Real.pi) (stem p):=differentiableAt_const _
  simp only [div_eq_mul_inv]
  exact (((hp.mul (hX.inv hw.ne')).mul (hX.mul ((hX.pow 2).inv (pow_ne_zero _ hw.ne')))).mul
    (ha.mul (((hX.pow 3).mul_const 8).inv (show omega (base (stem p))^3*8≠0 by positivity)))).mul (hg.inv hm.ne')
theorem identity:∀ᶠv in 𝓝 (stem p),DN (a.gap H) (origin v)=pressure v*a.fact H v:=by
  filter_upwards [a.jet H,a.weak_mark] with v hy hz
  let r:=base v
  have hr:=hz.1.rest
  have hp:=hr.freq_pos
  have he:=hr.first
  unfold Knit.D fact pressure
  rw [hr.grade,show (origin v).1=(v,0) from rfl,hy.2]
  simp only [Chambers.Hopf.pref,model_field,FourCycles.Confinement.turnTime]
  have hc:Chambers.Hopf.first (model r) (vertex r)=r.A*Ascend.score r/(omega r)^3:=
    (eq_div_iff (pow_ne_zero 3 hp.ne')).mpr (by rw [mul_comm];exact he)
  change 2*Real.pi/omega r*(omega r/(omega r)^2)*(Chambers.Hopf.first (model r) (vertex r)/8)/_=_
  rw [hc];unfold r;ring
theorem slope {s:ℝ→Key} (hd:DifferentiableAt ℝ s 0) (he:s 0=stem p)
    (hz:Ascend.score p=0) (hg:0<deriv (pressure ∘ s) 0):0<deriv (fun t=>DN (a.gap H) (origin (s t))) 0:=by
  have hS:Tendsto s (𝓝 0) (𝓝 (stem p)):=by rw [←he];exact hd.continuousAt.tendsto
  have hr:HasDerivAt (pressure ∘ s) (deriv (pressure ∘ s) 0) 0:=
    (differentiableAt_of_deriv_ne_zero hg.ne').hasDerivAt
  have hA:=a.fact_reg H
  rw [←he] at hA
  have h₀: (pressure ∘ s) 0=0:=by rw [Function.comp_apply,he,a.pressure_eq,hz]
  have h₁:=hS.eventually (a.identity H)
  have hs:= ((hr.fun_mul (hA.comp 0 hd).hasDerivAt).congr_of_eventuallyEq h₁).deriv
  rw [hs,h₀,zero_mul,add_zero,Function.comp_apply,he]
  exact mul_pos hg (a.fact_pos H)
end Design
end Reel
end Arch
end Chambers.Ascend.Dune

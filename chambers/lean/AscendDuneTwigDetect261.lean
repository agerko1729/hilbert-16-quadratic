import AscendDuneTwigJet261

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

namespace Twig
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth)
open Knit (frame origin stem key put frame_origin frame_reg put_stem Vars M W D Row Key W_coeff W_smooth M_smooth yard)
local notation "DN" => Knit.D
local notation "origin" => Knit.origin
variable {L R:ℝ}
open FourCycles.Focus.General (D4 mode F4 F6)
namespace Design
variable (a:Design p) (H:Signed (field (model p)) (vertex p))

open Knit (raise dh unroll unroll_D Graph matching rail)
def Behaves (a:Design p) (Y:Row→ℝ) (v:Vars):=
  let c:=param (frame v)
  let m:=a.mark (frame v)
  let x:=v.1.2
  0<x→ (Cross c m x ↔ raise Y v.1=v.2) ∧ (Cross c m x→(deriv (Δ c m) x=0↔rail Y v.1=0))
theorem behaves (s:Graph (DN (a.gap H)) (stem p)):∀ᶠv in 𝓝 (origin (stem p)),a.Behaves s.Y v:=by
  let F:=yard (DN (a.gap H))
  let K:=M (a.gap H)
  have hh:ContinuousAt (dh F) (origin (stem p)):=
    (s.regular.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have hk:ContDiffAt ℝ 1 K (origin (stem p)):=M_smooth (a.smooth H) 1
  have hm:0<(a.mark (codeP p)).2:=by rw [a.point];exact a.weak.pos
  filter_upwards [eventually_eventually_nhds.mpr (a.physical_norm H),s.detect,
    continuousAt_fst.eventually (eventually_eventually_nhds.mpr s.level),
    continuousAt_fst.eventually (s.reg.eventually (by simp)),s.regular.eventually (by simp),
    hh.eventually_mem (Ioi_mem_nhds s.pos),hk.eventually (by simp),
    hk.continuousAt.eventually_mem (Ioi_mem_nhds (a.margin H)),a.frame_tends.eventually a.solved,
    a.frame_tends.eventually (a.reg.continuousAt.snd.eventually_mem (Ioi_mem_nhds hm))]
    with v hG hD hL hY hF h₀ hK hP hz hm hr
  obtain ⟨hA,he⟩:=hG.self_of_nhds hr
  let c:=param (frame v)
  let m:=a.mark (frame v)
  let r:=v.1.2
  have hT:Cross c m r ↔ F v=0:=by
    constructor
    · intro hx
      exact (mul_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr hx.fix))).resolve_left (mul_pos hr hP).ne'
    intro hv
    exact ⟨hz,hm,hA,sub_eq_zero.mp (he.trans (mul_eq_zero_of_right _ hv))⟩
  refine ⟨hT.trans hD,fun hx=>?_⟩
  have h₁:=hT.mp hx
  have hR:=matching (v:=v) (hY.differentiableAt (by decide)) (hF.differentiableAt (by decide)) hL (hD.mp h₁)
  have hI:=unroll_D v
  have hu:Δ c m=ᶠ[𝓝 r](fun x=>x*K (unroll v x)*F (unroll v x)):=by
    filter_upwards [hI.continuousAt.eventually hG,Ioi_mem_nhds hr] with x hE hX
    exact (hE hX).2
  have hJ:HasDerivAt (Δ c m) (r*K v*(-dh F v*(r*rail s.Y v.1))) r:=by
    have hd:=(hK.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hI
    apply ((((hasDerivAt_id' r).mul hd).mul hR).congr_of_eventuallyEq hu).congr_deriv
    simp only [Function.comp_apply,show unroll v r=v from rfl,show yard (DN (a.gap H)) v=0 from h₁,mul_zero,zero_add]
    rfl

  rw [hJ.deriv,mul_eq_zero,mul_eq_zero,mul_eq_zero,mul_eq_zero]
  change 0<dh F v at h₀
  change 0<K v at hP
  simp only [neg_eq_zero,h₀.ne',hP.ne',show r≠0 from hr.ne',false_or]
end Design
end Twig
end Arch
end Chambers.Ascend.Dune

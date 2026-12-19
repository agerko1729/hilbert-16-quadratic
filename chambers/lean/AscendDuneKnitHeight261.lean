import AscendDuneKnitSlope261
import AscendDuneKnitJet261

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

namespace Design
variable (a:Design p) (H:Signed (field (model p)) (vertex p))

theorem regular:ContDiffAt ℝ 2 (D (a.gap H)) (origin (stem p)):=
  ((W_smooth (a.smooth H) 2).comp (origin (stem p)) contDiffAt_fst).div
    (M_smooth (a.smooth H) 2) (a.margin H).ne'
theorem physical_norm:∀ᶠ v in 𝓝 (origin (stem p)),0<v.1.2→
    HasRay (param (frame v)).field (a.mark (frame v)) v.1.2 ∧
    Δ (param (frame v)) (a.mark (frame v)) v.1.2=
      v.1.2*M (a.gap H) v*yard (D (a.gap H)) v:=by
  filter_upwards [a.physical H,(M_smooth (a.smooth H) 1).continuousAt.eventually_ne (a.margin H).ne',
    Knit.factor ((a.jet H).mono (fun _ h=>h.1))] with v hv he hu hr
  refine ⟨(hv hr).1,?_⟩
  rw [(hv hr).2,hu]
  unfold yard D;field_simp
theorem increases (s:Graph (D (a.gap H)) (stem p)) (hz:Hopf.first (model p) (vertex p)=0):
    0<deriv (fun t=>s.Y (tilt (stem p) t,0)) 0:=by
  let q:=stem p
  have hS:Tendsto (tilt q) (𝓝 0) (𝓝 q):=by
    have hg:Continuous (tilt q):=by unfold tilt;fun_prop
    simpa using hg.tendsto 0
  let X:=fun t=>W (a.gap H) (tilt q t,0)
  let Z:=fun t=>M (a.gap H) (origin (tilt q t))
  have he:(fun t=>s.Y (tilt q t,0))=ᶠ[𝓝 (0:ℝ)](fun t=> -(X t/Z t)):=hS.eventually s.coeff
  have hP:0<Z 0:=by unfold Z;rw [tilt_zero];exact a.margin H
  obtain ⟨h₀,h₁⟩:=a.lower H hz
  have hX:X 0=0:=by unfold X;rw [tilt_zero];exact h₀
  have hY:deriv X 0<0:=h₁
  have hZ:DifferentiableAt ℝ Z 0:=by
    have hm:=M_smooth (a.smooth H) 1
    rw [←tilt_zero (stem p)] at hm
    exact (hm.differentiableAt one_ne_zero).comp (f:=fun t=>origin (tilt q t)) 0 (by unfold origin tilt;fun_prop)
  have hd:=(((differentiableAt_of_deriv_ne_zero hY.ne).hasDerivAt.fun_div hZ.hasDerivAt hP.ne').fun_neg).congr_of_eventuallyEq he
  rw [hd.deriv,hX,zero_mul,sub_zero]
  exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hY hP) (sq_pos_of_pos hP))

def Behaves (a:Design p) (Y:Row→ℝ) (v:Vars):=
  let c:=param (frame v)
  let m:=a.mark (frame v)
  let x:=v.1.2
  0<x→ (Cross c m x ↔ raise Y v.1=v.2) ∧ (Cross c m x→(deriv (Δ c m) x<0↔0<rail Y v.1))
theorem behaves (s:Graph (D (a.gap H)) (stem p)):∀ᶠv in 𝓝 (origin (stem p)),a.Behaves s.Y v:=by
  let F:=yard (D (a.gap H))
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
    simp only [Function.comp_apply,show unroll v r=v from rfl,show yard (D (a.gap H)) v=0 from h₁,mul_zero,zero_add]
    rfl
  rw [hJ.deriv]
  constructor
  · intro h
    exact pos_of_mul_pos_right (pos_of_mul_neg_right (neg_of_mul_neg_right h (mul_pos hr hP).le)
      (neg_nonpos.mpr h₀.le)) hr.le
  intro h
  exact mul_neg_of_pos_of_neg (mul_pos hr hP) (mul_neg_of_neg_of_pos (neg_neg_of_pos h₀) (mul_pos hr h))
end Design
end Knit
end Arch

end Chambers.Ascend.Dune

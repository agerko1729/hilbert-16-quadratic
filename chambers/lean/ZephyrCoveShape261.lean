import ZephyrBluffEnd261
import AscendDuneReelProbe261
import AscendDuneKnitLanding261
import AscendDuneReelDetect261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Cove
open Arch.Knit (Key Row Vars key stem tilt put put_stem raise frame W M yard Up Window PeakLevel rail rising solve Graph raise_deriv)
open Arch.Reel (Design Pole)
open FourCycles.Confinement (Signed)
local notation "DN" => Arch.Knit.D
local notation "base" => Arch.Reel.Design.base
local notation "origin" => Arch.Knit.origin
variable {t L R:ℝ} {Y:Row→ℝ}
variable (a:Design p) (H:Signed (field (model p)) (vertex p))
open Arch.Knit (dh unroll unroll_D matching M_smooth)
def flip (Y:Row→ℝ):=fun x=> - Y x
@[simp] theorem raise_flip (w:Row):raise (flip Y) w= -raise Y w:=by unfold raise flip;ring
@[simp] theorem rail_flip (w:Row):rail (flip Y) w= -rail Y w:=by
  unfold rail flip;rw [fderiv_fun_neg,neg_apply];ring
def Shape (a:Design p) (Y:Row→ℝ) (v:Vars):=
  let c:=param (frame v)
  let m:=a.mark (frame v)
  let x:=v.1.2
  0<x→ (Cross c m x ↔ raise Y v.1= -v.2) ∧ (Cross c m x→(0<deriv (Δ c m) x↔0<rail Y v.1))
theorem behaves (s:Graph (DN (a.gap H)) (stem p)):∀ᶠv in 𝓝 (origin (stem p)),Shape a (flip s.Y) v:=by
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
  refine ⟨by rw [raise_flip,neg_inj];exact hT.trans hD,fun hx=>?_⟩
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

  change 0<dh F v at h₀
  change 0<K v at hP
  rw [hJ.deriv,rail_flip,show r*K v*(-dh F v*(r*rail s.Y v.1))=(r*K v*dh F v*r)*(-rail s.Y v.1) by ring]
  exact mul_pos_iff_of_pos_left (mul_pos (mul_pos (mul_pos hr hP) h₀) hr)
end Cove

end Zephyr
end Chambers.Ascend.Dune

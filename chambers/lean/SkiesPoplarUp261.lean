import SkiesPoplarAvoid261
import AscendValeBright261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Poplar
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
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}
open Vale (Pin depth)
open FourCycles.Confinement (Signed)
variable {i:Patch→Plane} {H:Confinement.Signed (field (model p)) (vertex p)}
abbrev SurfacePair:=ℝ×Patch

open Vale.Germ (mark gap scale)
def shiftZ (a r:ℝ) (z:Patch×ℝ):=code (push (form z.1) a r z.2)
@[simp] theorem shift_zero (a r:ℝ) (z:Patch):shiftZ a r (z,0)=z:=by simp [shiftZ]
theorem shift_reg (a r:ℝ):ContDiff ℝ 1 (shiftZ a r):=by unfold shiftZ code Ascend.base push Basin.form;dsimp;fun_prop
theorem shift_depth (z:Patch) (a r t:ℝ):depth (shiftZ a r (z,t))=depth z+t*(r-(z.2.1-a)^2):=by
  simp only [Vale.depth,shiftZ,Ascend.height,Ascend.ceiling,code,Ascend.base,Basin.form,push,Params.t];ring
def normal (i:Patch→Plane) (H:Confinement.Signed (field (model p)) (vertex p)):=Vale.Germ.gap i H ∘ Vale.Germ.mark
theorem normal_reg (h:Mark p) (hi:Pin p (vertex p) i):ContDiffAt ℝ 1 (normal i H) (0,code p):=by
  have hv:=Vale.Germ.gap_reg h hi H 1
  rw [←Vale.Germ.mark_start h] at hv
  exact hv.comp (0,code p) (Vale.Germ.mark_reg h.toArea.toIndex).contDiffAt
open Vale Vale.Germ RootsChart in
theorem floor (h:Mark p) (hi:Pin p (vertex p) i):
    ∀ᶠz in 𝓝 (code p),normal i H (0,z)=depth z*Vale.Germ.scale i H (0,z):=by
  have hh:=(input_reg h.toArea.toIndex hi).continuousAt.tendsto
  rw [input_base hi] at hh
  have he:=hh.eventually (Hopf.gap_zero H (point_trace h))
  have hw:=Vale.Germ.lift h
  filter_upwards [hw.eventually he,hw.eventually (bud_near h hi)] with z hh ht
  have heq:Vale.Germ.gap i H ((z,0),0)=0:=by
    obtain ⟨hu,hv⟩:=ht (cap_depth z 0)
    have he:input i (Vale.Germ.cap z 0)=anchor (form (Vale.Germ.cap z 0)):=Prod.ext rfl hv
    change Signed.gap H (Hopf.rad (input i (Vale.Germ.cap z 0)))=0
    rw [he] at hh ⊢
    rw [(hh ((evalu ..).symm.trans hu.zero)).2]
    simp [anchor,←trace,hu.weak]
  have ho:=FlatSheet.divided (Vale.Germ.gap i H) (z,0) (depth z)
  rw [heq,zero_add] at ho
  exact ho
theorem up (h:Mark p) (hi:Pin p (vertex p) i) (hr:0<r):
    0<deriv (fun t=>normal i H (0,shiftZ p.A r (code p,t))) 0:=by
  let F:=fun t:ℝ=>shiftZ p.A r (code p,t)
  have h₀:F 0=code p:=shift_zero ..
  have ht:DifferentiableAt ℝ F 0:=((shift_reg ..).differentiable one_ne_zero _).comp 0 (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hv:∀ᶠt in 𝓝 (0:ℝ),normal i H (0,F t)=depth (F t)*Vale.Germ.scale i H (0,F t):=by
    have hh:=ht.continuousAt.tendsto;rw [h₀] at hh;exact hh.eventually (floor h hi)
  have hd:HasDerivAt (fun t=>depth (F t)) r 0:=by
    have he:(fun t=>depth (F t))=fun t=>t*r:=by
      ext t;rw [show depth (F t)=_ from shift_depth (code p) p.A r t,Vale.depth_zero h]
      simp [code,Ascend.base]
    rw [he];simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const r
  have hs:DifferentiableAt ℝ (fun t=>Vale.Germ.scale i H (0,F t)) 0:=by
    have hh:= (Vale.Germ.scale_reg (H:=H) h hi).differentiableAt one_ne_zero
    rw [←h₀] at hh
    exact hh.comp (f:=fun t:ℝ=>((0:ℝ),F t)) 0 ((differentiableAt_const _).prodMk ht)
  have hh:=((hd.fun_mul hs.hasDerivAt).congr_of_eventuallyEq hv).deriv
  rw [h₀,Vale.depth_zero h,zero_mul,add_zero] at hh
  exact hh.symm ▸ mul_pos hr (Vale.Germ.scale_peak h hi)
end Chambers.Skies.Median.Haven.Poplar
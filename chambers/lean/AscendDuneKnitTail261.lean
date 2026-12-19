import AscendDuneKnitDesign261
import AscendDuneKnitShift261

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

def value (w:Shelf.Site×ℝ):=Δ (param w.1) (a.mark w.1) w.2
theorem value_reg (hx:HasRay p.field (vertex p) r):AnalyticAt ℝ a.value (codeP p,r):=by
  have h₀:HasRay (param (codeP p)).field (a.mark (codeP p)) r:=by simpa [a.point]
  have h₁:(param (codeP p)).field.eval (a.mark (codeP p))=0:=by simpa [a.point] using a.weak.rest.zero
  have he:AnalyticAt ℝ (fun v:Shelf.Site×ℝ=>(v.2,v.1)) (codeP p,r):=analyticAt_snd.prod analyticAt_fst
  exact (regular_ray (Shelf.smooth (v:=codeP p) a.weak.left) a.reg h₀ h₁).1.comp_of_eq he rfl
theorem value_D {v:Shelf.Site×ℝ}(h:DifferentiableAt ℝ a.value v):
    deriv (Δ (param v.1) (a.mark v.1)) v.2=fderiv ℝ a.value v (0,1):=by
  have hd:=h.hasFDerivAt.comp_hasDerivAt_of_eq v.2 ((hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id' v.2)) rfl
  exact hd.deriv
theorem outside (h:Board p (vertex p) R) (hs:0≤Ascend.score p) (hL:0<L):
    ∀ᶠ w in 𝓝 (codeP p),∀x∈Icc L R,Cross (param w) (a.mark w) x → deriv (Δ (param w) (a.mark w)) x<0:=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  have hr:=h.stem _ ⟨hL.trans_le hx.1,hx.2⟩
  have ha:=a.value_reg hr
  by_cases he:Δ p (vertex p) x=0
  · have hg:=terminal_falls a.weak.rest a.weak.angle hs x ⟨h.zero,h.upper,hr,sub_eq_zero.mp he⟩
    have hd:ContinuousAt (fun v=>fderiv ℝ a.value v (0,1)) (codeP p,x):=
      ((ha.contDiffAt (n:=1)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    have hv:fderiv ℝ a.value (codeP p,x) (0,1)<0:=by rw [←a.value_D ha.differentiableAt];simpa [a.point] using hg
    filter_upwards [ha.eventually_analyticAt,hd.eventually_mem (Iio_mem_nhds hv)] with v hv hs _
    rw [a.value_D hv.differentiableAt];exact hs
  have hg:a.value (codeP p,x)≠0:=by simpa [value,a.point]
  filter_upwards [ha.continuousAt.eventually_ne hg] with v hv hx
  exact (hv (sub_eq_zero.mpr hx.fix)).elim
def Safe (w:Shelf.Site) (L:ℝ):= (param w).θ<0 ∧ (∃R,Board (param w) (a.mark w) R) ∧
    ∀x,L<x → Cross (param w) (a.mark w) x → deriv (Δ (param w) (a.mark w)) x<0
theorem safe (h:Near f p) (hs:0≤Ascend.score p) (hL:0<L):∀ᶠw in 𝓝 (codeP p),a.Safe w L:=by
  obtain ⟨R,hR⟩:=h.drag.deck (m:=vertex p) h.pos h.toWeak.rest.zero
  have hg:Board (param (codeP p)) (a.mark (codeP p)) R:=by simpa [a.point]
  have hh:(param (codeP p)).field.trace (a.mark (codeP p))=0:=by simpa [a.point] using h.toWeak.rest.weak
  filter_upwards [a.outside hR hs hL,hg.around a.reg hh.ge,a.solved,
    (Arch.steady hg.toSun).1.eventually_mem (Iio_mem_nhds (by simpa using h.angle))] with w hw he hu hθ
  exact ⟨hθ,⟨R,he hu⟩,fun x hx hv=>hw _ ⟨hx.le,((he hu).free _ hv).le⟩ hv⟩
theorem Safe.hard (hw:a.Safe v L) (hv:0<v.2.2.2)
    (hf:∀x∈Ioc 0 L,Cross (param v) (a.mark v) x → deriv (Δ (param v) (a.mark v)) x<0):Rig 1 false (param v):=by
  obtain ⟨R,hR⟩:=hw.2.1
  rw [←Shelf.height_form,←height_eq hR.toSun.range] at hv
  have hs:Falling (param v) (a.mark v):=fun x hx=>(le_or_gt x L).elim (fun hy=>hf x ⟨hx.ray.pos,hy⟩ hx)
    (fun hy=>hw.2.2 x hy hx)
  exact hs.rig hR (hR.toGood.heat (b:=false) hR.upper hR.zero hv)
end Design
end Knit
end Arch

end Chambers.Ascend.Dune

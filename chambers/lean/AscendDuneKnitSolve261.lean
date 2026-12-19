import AscendDuneKnitFactor261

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

abbrev Row:=Key×ℝ
def yard (D:Vars→ℝ) (v:Vars):=v.2+v.1.2^2*D v
def raise (Y:Row→ℝ) (w:Row):=w.2^2*Y w
def dh (F:Vars→ℝ) (v:Vars):=fderiv ℝ F v (0,1)
variable {q:Key} {D:Vars→ℝ}
theorem yard_deriv (h:ContDiffAt ℝ 2 D (origin q)):
    ContDiffAt ℝ 2 (yard D) (origin q) ∧
    (fderiv ℝ (yard D) (origin q)).comp (ContinuousLinearMap.inr ℝ Row ℝ)=ContinuousLinearMap.id ℝ ℝ:=by
  have hg:ContDiffAt ℝ 2 (yard D) (origin q):=by unfold yard;fun_prop
  refine ⟨hg,?_⟩
  have hi:HasFDerivAt (fun r:ℝ=>((q,0),r)) (ContinuousLinearMap.inr ℝ Row ℝ) 0:=
    (hasFDerivAt_const (𝕜:=ℝ) (q,(0:ℝ)) (0:ℝ)).prodMk (hasFDerivAt_id (𝕜:=ℝ) 0)
  have he:yard D ∘ (fun r:ℝ=>((q,0),r))=id:=by funext r;simp [yard]
  have hx:=(hg.differentiableAt (by decide)).hasFDerivAt.comp 0 hi
  rw [he] at hx
  exact hx.unique (hasFDerivAt_id (𝕜:=ℝ) 0)

structure Graph (D:Vars→ℝ) (q:Key) where
  Y:Row→ℝ
  reg:ContDiffAt ℝ 2 Y (q,0)
  coeff:∀ᶠz in 𝓝 q,Y (z,0)= -D (origin z)
  level:∀ᶠw in 𝓝 (q,(0:ℝ)),yard D (w,raise Y w)=0
  detect:∀ᶠv in 𝓝 (origin q),yard D v=0↔raise Y v.1=v.2
  regular:ContDiffAt ℝ 2 (yard D) (origin q)
  pos:0<dh (yard D) (origin q)
theorem solve (h:ContDiffAt ℝ 2 D (origin q)):Nonempty (Graph D q):=by
  obtain ⟨hh,he⟩:=yard_deriv h
  have hp:dh (yard D) (origin q)=1:=DFunLike.congr_fun he 1
  have hi : ((fderiv ℝ (yard D) (origin q)).comp (ContinuousLinearMap.inr ℝ Row ℝ)).IsInvertible := by
    rw [he];exact ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  let L := hh.implicitFunction (by decide) hi
  have hc : ContDiffAt ℝ 2 L (q,0) := hh.contDiffAt_implicitFunction (by decide) hi
  have hc₀ : L (q,0) = 0 := hh.implicitFunction_apply_self (by decide) hi
  let Y:=fun w=> -D (w,L w)
  have h₀:yard D (origin q)=0:=by simp [yard,origin]
  have hT:∀ᶠw in 𝓝 (q,(0:ℝ)),yard D (w,L w)=0:=by
    have hm:=hh.eventually_apply_implicitFunction (by decide) hi
    rw [h₀] at hm;exact hm
  have hY:L=ᶠ[𝓝 (q,0)] raise Y:=by
    filter_upwards [hT] with w hw
    unfold yard at hw;unfold raise Y;linarith only [hw]
  have hR:ContDiffAt ℝ 2 Y (q,0):=by
    have h₁:ContDiffAt ℝ 2 D ((q,0),L (q,0)):=by rw [hc₀];exact h
    exact (h₁.comp (q,0) (contDiffAt_id.prodMk hc)).neg
  refine ⟨⟨Y,hR,?_,?_,?_,hh,by rw [hp];norm_num⟩⟩
  · filter_upwards [(show ContinuousAt (fun z:Key=>(z,(0:ℝ))) q by fun_prop).eventually hY] with z hz
    have hZZ:L (z,0)=0:=by rw [hz];simp [raise]
    simp only [Y,hZZ,origin]
  · filter_upwards [hY,hT] with w hw ht
    rwa [hw] at ht
  filter_upwards [hh.eventually_apply_eq_iff_implicitFunction (by decide) hi,
    (continuousAt_fst (p:=origin q)).eventually hY] with v hv he
  rw [h₀] at hv
  rw [←he];exact hv
end Knit
end Arch

end Chambers.Ascend.Dune

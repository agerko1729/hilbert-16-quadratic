import AscendDuneTwigShift261
import AscendDuneTwigBand261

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

open FourCycles.Confinement.Hopf (Bands band_birth inner_sign near_good)
open FourCycles.Confinement (LyapOrder)
variable {b:Bool}

open Design (pressure)
open Knit.Design (setR)
variable {a:Design p} {H:Signed (field (model p)) (vertex p)}
variable {d:Plane} {u w:Shelf.Site}

def needle (d:Plane):Shelf.Site×ℝ:=((0,d.1,d.2,0),0)
def step (d:Plane) (v:Shelf.Site×ℝ) (t:ℝ):=(shift d v.1 t,v.2)
theorem step_D (d:Plane) (v:Shelf.Site×ℝ) (t:ℝ):HasDerivAt (step d v) (needle d) t:=by
  have he:step d v=(fun s=>v+s • needle d):=by funext s;ext <;> simp [step,shift,put,walk,key,needle]
  rw [he];simpa using ((hasDerivAt_id' t).smul_const (needle d)).const_add v
@[simp] theorem step_zero (d:Plane) (v:Shelf.Site×ℝ):step d v 0=v:=by simp [step]
def radial (a:Design p) (H:Signed (field (model p)) (vertex p)) (v:Shelf.Site×ℝ):=slopeTest a H v.1 v.2
theorem Field.descend (h:Field p b) (a:Design p) (H:Signed (field (model p)) (vertex p)):
    ∃d,∀ᶠv in 𝓝 (codeP p,0),fderiv ℝ (radial a H) v (needle d)*sign b<0 ∧ DifferentiableAt ℝ (radial a H) v:=by
  obtain ⟨d,hd⟩:=h.disturb
  have he:=a.slope H (show DifferentiableAt ℝ (walk d (stem p)) 0 by unfold walk;fun_prop)
    (walk_zero _ _) h.score hd
  let F:=radial a H
  let v:Shelf.Site×ℝ:=(codeP p,0)
  have hC:ContDiffAt ℝ 2 F v:=smoothTest a H
  have h₀:0<fderiv ℝ F v (needle d):=by
    have hu:HasDerivAt (F ∘ step d v) (fderiv ℝ F v (needle d)) 0:=
      (hC.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _ (step_D ..) (step_zero ..).symm
    rw [←hu.deriv]
    have eq:F ∘ step d v=fun t=>DN (a.gap H) (origin (walk d (stem p) t)):=by
      funext t;unfold F radial step shift v slopeTest setR
      simp only [Function.comp_apply,Knit.key_code,Knit.key_put,h.rest.level]
      rfl
    rwa [eq]
  let D:=(-sign b) • d
  have hw:fderiv ℝ F v (needle D)*sign b<0:=by
    have hh:needle D=(-sign b) • needle d:=by ext <;> simp [needle,D]
    rw [hh,map_smul,smul_eq_mul]
    cases b <;> simpa [sign] using h₀
  have hc:ContinuousAt (fun w=>fderiv ℝ F w (needle D)*sign b) v:=
    ((hC.continuousAt_fderiv (by decide)).clm_apply continuousAt_const).mul continuousAt_const
  refine ⟨D,?_⟩
  filter_upwards [hc.eventually_mem (Iio_mem_nhds hw),hC.eventually (by simp)] with u hu hr
  exact ⟨hu,hr.differentiableAt (by decide)⟩
theorem costs (a:Design p) (H:Signed (field (model p)) (vertex p)) (b:Bool):
    ∀ᶠu:Shelf.Site×ℝ in 𝓝 (codeP p,0),0<u.2 →
      (Δ (param u.1) (a.mark u.1) u.2*sign b<0 ↔ u.1.2.2.2*sign b+u.2^2*(radial a H u*sign b)<0):=by
  have ht:Tendsto (fun u:Shelf.Site×ℝ=>setR u.1 u.2) (𝓝 (codeP p,0)) (𝓝 (origin (stem p))):=by
    rw [←zero_set a.weak.rest]
    apply ContinuousAt.tendsto
    unfold setR key;fun_prop
  filter_upwards [ht.eventually (a.physical_norm H),
    ht.eventually ((M_smooth (a.smooth H) 1).continuousAt.eventually_mem (Ioi_mem_nhds (a.margin H)))] with u hh hv hp
  have he:Δ (param u.1) (a.mark u.1) u.2=
      u.2*M (a.gap H) (setR u.1 u.2)*(u.1.2.2.2+u.2^2*radial a H u):=(hh hp).2
  rw [he,mul_assoc,add_mul,mul_assoc (u.2^2)]
  exact ⟨fun he=>neg_of_mul_neg_right he (mul_pos hp hv).le,mul_neg_of_pos_of_neg (mul_pos hp hv)⟩
end Twig
end Arch
end Chambers.Ascend.Dune

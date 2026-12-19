import AscendDuneRillSize261
import AscendDuneRillTip261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Chord
open Arch
open Arch.Reel (Design Pole)
open Arch.Knit (stem Vars Graph key)
open Boom.Splash.Pond (readP read_reg root_read)
open FourCycles.Confinement (Signed)
variable (a:Design p) (V:Signed (field (model p)) (vertex p))

variable {d:Base}
theorem height_zero (h:Pole p) (hd:d.2.2=0) (t:ℝ):(street p d t).2.2.2=0:=by
  rw [street_eq h.toSun];change (codeP p).2.2.2 + t*d.2.2=0
  rw [hd,mul_zero,add_zero];exact h.rest.level
theorem rate (hz:Ascend.score p=0) (hd:d.2.2=0) (hv:jd' p d<0):
    fderiv ℝ (D a V) (pt p 0) (crosswind p d,0)<0:=by
  have hp:=a.weak.toSun
  let G:=fun t:ℝ=>(street p d t,(0:ℝ))
  let K:=fun t=>key (street p d t)
  have hc:K 0=stem p:=by simp [K,street_zero hp]
  have hy:G 0=pt p 0:=by simp [G,street_zero hp,pt]
  have hG:HasDerivAt G (crosswind p d,0) 0:=by
    simpa only [G,street_eq hp,one_smul] using ((((hasDerivAt_id' (0:ℝ)).smul_const (crosswind p d)).const_add (codeP p)).prodMk (hasDerivAt_const 0 (0:ℝ)))
  have hK:DifferentiableAt ℝ K 0:=by simp only [K,key,street_eq hp];fun_prop
  have hu:Tendsto K (𝓝 0) (𝓝 (stem p)):=by rw [←hc];exact hK.continuousAt
  have he:(D a V ∘ G) =ᶠ[𝓝 0] (fun t=>J p (line p d t)*a.fact V (K t)):=by
    filter_upwards [hu.eventually (a.identity V),hu.eventually a.weak_mark] with t ht hh
    have h₁:=height_zero a.weak hd t
    have h₂:readP (G t)=Knit.origin (K t):=by simp only [G,K,readP,Knit.origin,h₁]
    have h₃:Reel.Design.base (K t)=body p (line p d t):=by
      unfold Reel.Design.base K;rw [←h₁,Knit.put_key];rfl
    have hb:Pole (body p (line p d t)):=h₃ ▸ hh.1
    have hx:(body p (line p d t)).β=(line p d t).2.1:=by simpa [total,hb.zero] using b_val hb.toSun
    change Knit.D _ (readP (G t))=_
    rw [h₂,ht,Reel.Design.pressure,h₃,hb.rest.grade,Ascend.score,hx];rfl
  have hW:=((a.fact_reg V).hasFDerivAt.comp_hasDerivAt_of_eq 0 hK.hasDerivAt hc.symm)
  have hw:=((J_D p d).fun_mul hW).congr_of_eventuallyEq he
  have hZ:J p (line p d 0)=0:=by rw [line_zero];simpa [J,read,total,a.weak.zero,Ascend.score] using hz
  have hD:=((smooth a V).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hG hy.symm
  have hj:=hD.unique hw
  simp only [Function.comp_apply,hZ,zero_mul,add_zero,hc] at hj
  rw [hj];exact mul_neg_of_neg_of_pos hv (a.fact_pos V)

end Chord
end Stream.Rill
end Chambers.Ascend.Dune

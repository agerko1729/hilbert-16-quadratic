import AscendDuneSillLeast261
import AscendDuneBraidWindow261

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

namespace Sill
open Basin (Area)
variable {i:Plane} {B:ℝ} {u d:Base}

open Braid (Facet)
open Arch.Knit (key put)
open Motion (col)
open Joint (loc)
variable {a:Scene p m} {k:Fold a x}
variable (r:Road k.value (codeP p)) (d:Base)
local notation "home" => (read p,(0:ℝ))

def lead (p:Params) (d:Base) (z:Base×ℝ):=put (key (frame p (z.1+z.2 • d))) 0
def bend (z:Base×ℝ):=r.inv (lead p d z)
def next (z:Base×ℝ):Base:=(z.1.1+z.2*d.1,z.1.2.1+z.2*d.2.1,(bend r d z).2.2.2)
def game (z:Base×ℝ):=body p (next r d z)
def ctr (z:Base×ℝ):=a.mark (bend r d z)
def edge (z:Base×ℝ):=k.turn (bend r d z)
theorem frame_eq (z:Base×ℝ):frame p (next r d z)=bend r d z:=by
  have he:key (bend r d z)=key (frame p (z.1+z.2 • d)):=r.key_eq _
  change put (key (frame p (z.1+z.2 • d))) (bend r d z).2.2.2=_
  rw [←he,Arch.Knit.put_key]
theorem game_eq (z:Base×ℝ):game r d z=param (bend r d z):=by unfold game body;rw [frame_eq]
theorem code_eq (z:Base×ℝ):codeP (game r d z)=bend r d z:=by rw [game_eq,Shelf.record]
theorem lead_reg (p:Params) (d:Base):ContDiff ℝ ⊤ (lead p d):=by unfold lead key put frame;fun_prop
theorem lead₀ (h:Facet p m x):lead p d home=Arch.Arc.Loom.route k.value (codeP p):=by
  simp only [lead,zero_smul,add_zero,frame_read h.toSun,Arch.Arc.Loom.route,Braid.zero k h]
theorem bend₀ (h:Facet p m x):bend r d home=codeP p:=by rw [bend,lead₀ d h,r.origin]
theorem next₀ (h:Facet p m x):next r d home=read p:=by
  rw [next,bend₀ r d h]
  simp only [zero_mul,add_zero,read,Shelf.code,←height_eq h.toSun.range];rfl
theorem game₀ (h:Facet p m x):game r d home=p:=by rw [game,next₀ r d h,body_read h.toSun]
theorem edge₀ (h:Facet p m x):edge r d home=x:=by rw [edge,bend₀ r d h,k.base]
theorem bend_reg (h:Facet p m x):AnalyticAt ℝ (bend r d) home:=
  r.smooth.comp_of_eq (lead_reg p d).contDiffAt.analyticAt (lead₀ d h)
theorem next_reg (h:Facet p m x):AnalyticAt ℝ (next r d) home:=by
  have hv:ContDiffAt ℝ ⊤ (bend r d) home:=(bend_reg r d h).contDiffAt
  apply ContDiffAt.analyticAt
  unfold next;fun_prop
theorem edge_reg (h:Facet p m x):AnalyticAt ℝ (edge r d) home:=
  k.smooth.comp_of_eq (bend_reg r d h) (bend₀ r d h)
theorem bends (h:Facet p m x):∀ᶠz in 𝓝 home,Facet (game r d z) (ctr r d z) (edge r d z):=by
  have hb:Tendsto (bend r d) (𝓝 home) (𝓝 (codeP p)):=by
    rw [←bend₀ r d h];exact (bend_reg r d h).continuousAt
  have hl:Tendsto (lead p d) (𝓝 home) (𝓝 (Arch.Arc.Loom.route k.value (codeP p))):=by
    rw [←lead₀ d h];exact (lead_reg p d).continuous.continuousAt
  filter_upwards [hb.eventually (Braid.nearby k h),hl.eventually r.value] with z hv he
  rw [game_eq];exact hv he

end Sill
end Stream.Rill
end Chambers.Ascend.Dune

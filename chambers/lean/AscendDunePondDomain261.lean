import AscendDunePondFloor261
import AscendDuneTwigProbe261
import AscendDuneTwigDetect261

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

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

namespace Pond
open Twig (Design Pole)
open Knit (stem Vars Graph frame)
open Squeeze (Sight)
local notation "DN"=>Knit.D
variable {u:Row}

open FourCycles.Confinement (Signed)
variable {a:Design p} {H:Signed (field (model p)) (vertex p)}
variable (s:Graph (DN (a.gap H)) (stem p))

def readP (w:Row):Vars:=((key w.1,w.2),w.1.2.2.2)
theorem read_reg:Continuous readP:=by unfold readP key;fun_prop
@[simp] theorem frame_read (u:Row):frame (readP u)=u.1:=rfl
theorem root_read (h:Rest p):readP (pt p 0)=Knit.origin (stem p):=by
  unfold readP pt;rw [h.level];rfl
def WellSet (u:Row):Prop:=Knit.raise s.Y (readP u).1=u.1.2.2.2 ∧ Knit.rail s.Y (readP u).1=0
structure Domain (u:Row):Prop where
  regular:ContinuousAt (Knit.rail s.Y) (readP u).1
  smooth:ContinuousAt (Knit.raise s.Y) (readP u).1
  good:Good (param u.1)
  sign:(param u.1).θ<0
  lean:Focused.strength (param u.1)<5
  upper:0<(a.mark u.1).2
  solved:(param u.1).field.eval (a.mark u.1)=0
  sight:Sight (param u.1) (a.mark u.1)
  detect:a.Behaves s.Y (readP u)
  coeff:s.Y (key u.1,0)= -DN (a.gap H) (Knit.origin (key u.1))
  positive:0<a.fact H (key u.1)
  value:DN (a.gap H) (Knit.origin (key u.1))=Design.pressure (key u.1)*a.fact H (key u.1)

theorem domain (h:Up p):∀ᶠu in 𝓝 (pt p 0),Domain s u:=by
  have hU:Good (param (codeP p)):=by simpa using a.weak.toGood
  have hY:0<(a.mark (codeP p)).2:=by rw [a.point];exact h.pos
  have hA:Tendsto (fun u:Row=>u.1) (𝓝 (pt p 0)) (𝓝 (codeP p)):=continuousAt_fst.tendsto
  have hQ:Tendsto (fun u:Row=>(u.1,a.mark u.1)) (𝓝 (pt p 0)) (𝓝 (codeP p,vertex p)):=by
    rw [←a.point];exact hA.prodMk_nhds (a.reg.continuousAt.tendsto.comp hA)
  have hD:Tendsto readP (𝓝 (pt p 0)) (𝓝 (Knit.origin (stem p))):=by rw [←root_read h.toRest];exact read_reg.tendsto _
  have hE:Tendsto (fun u:Row=>key u.1) (𝓝 (pt p 0)) (𝓝 (stem p)):=hD.fst_nhds.fst_nhds
  have hV:=Shelf.valid (v:=codeP p) (by simpa using h.side) (by simpa using h.away)
  have hC:Continuous (fun u:Shelf.Site=>Focused.strength (param u)):=by unfold Focused.strength Shelf.form;fun_prop
  filter_upwards [hD.fst_nhds.eventually ((Knit.rail_reg s.reg).eventually (by simp)),
    hD.fst_nhds.eventually (s.reg.eventually (by simp)),hA.eventually hU.near,hA.eventually hV,
    hA.eventually (hC.continuousAt.eventually_mem (Iio_mem_nhds (show Focused.strength (param (codeP p))<5 by simpa using h.short))),
    hA.eventually (a.reg.continuousAt.snd.eventually_mem (Ioi_mem_nhds hY)),hA.eventually a.solved,
    hQ.eventually ((Squeeze.sight h).near h.toSun),hD.eventually (a.behaves H s),
    hE.eventually s.coeff,hE.eventually ((a.fact_reg H).continuousAt.eventually_mem (Ioi_mem_nhds (a.fact_pos H))),
    hE.eventually (a.identity H)] with u hg hr hv hW hl hy he hK hd hc hp hX
  exact ⟨hg.continuousAt,(continuousAt_snd.pow 2).mul hr.continuousAt,hv,hW.1.theta,hl,hy,he,hK,hd,hc,hp,hX⟩
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

import AscendDuneSqueezeRail261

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

namespace Squeeze
open Bautin.Sky (slope Canopy res_expand)
local notation "N"=>Bautin.Sky.slope

theorem no_hollow (h:Rig 2 false p) (hg:Good p) (ha:0<m.2) (he:p.field.eval m=0) (hv:Sight p m) (ht:p.θ<0):
    ¬Hollow p:=by
  intro hr
  obtain ⟨x,z,h⟩:=h
  have hx:x=m:=h.toSun.upper_eq h.pure ha he h.up h.zero
  subst x
  let w:=h.toSun.well ht h.pure h.up h.zero
  let u:=awning hr w.region
  apply no_canopy w h.pure h.rises₂ u
  apply (w.canopy_at u 0).mp
  rw [show launch m 0=m by simp [launch]]
  refine ⟨ha,?_⟩
  rw [Canopy.span_run,←evalu,he,Prod.snd_zero,sub_zero]
  exact hv.2
theorem no_back (ht:Touch 2 false f (codeP p)) (hg:Good p) (ha:0<m.2) (he:p.field.eval m=0)
    (hv:Sight p m) (hθ:p.θ<0):¬Nonempty (Flight p.flipped):=by
  rintro ⟨u⟩
  obtain ⟨a⟩:=scene hg.toSun ha he ((determinant ..).trans_gt (hg.pure _ ((evalu ..).symm.trans he)))
  have hw:Tendsto (fun v=>(v,a.mark v)) (𝓝 (codeP p)) (𝓝 (codeP p,m)):=by
    simpa [a.point] using (continuousAt_id.prodMk a.smooth.continuousAt).tendsto
  have hh:=hw.eventually (hv.near hg.toSun)
  have hH:∀ᶠv in 𝓝 (codeP p),Hollow (param v):=(hollow hv (hg.toSun.large hθ) u).near hg.toSun
  have hS:=Shelf.valid (v:=codeP p) (by simpa using hg.toSun.large hθ) (by simpa using hg.away)
  obtain ⟨v,⟨m,z,h⟩,hz,he,hv,hh,hS⟩:=(ht.rig.and_eventually
    (((hw.snd_nhds.snd_nhds).eventually (Ioi_mem_nhds ha)).and (a.solved.and (hh.and (hH.and hS))))).exists
  exact no_hollow ⟨_,_,h⟩ h.good hz he hv hS.1.theta hh
theorem passes (h:Bend p m x) (hs:Sight p m) (ht:Touch 2 false f (codeP p)) (d:Base):
    permit p d 0:=.inr (.inr ⟨no_back ht h.good h.edge.pos h.edge.zero hs h.side.theta,rfl⟩)
end Squeeze
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

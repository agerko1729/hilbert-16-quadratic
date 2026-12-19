import ZephyrSlopeAdjust261
import ZephyrSlopeBridge261
import ZephyrSlopeSignal261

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
namespace Zephyr.Slope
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
variable {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
open Arch.Arc
open Motion (col Q)
open Joint (loc)
open Dune.Course (integral)
variable {L R:ℝ} {σ:Plane} {V:ℝ→ℝ}

open Arch.Arc.Loom (Scene)
theorem incident (u:Flight p) (w:Peak p) (a:Scene p m) (hx:Cross p m x) (hd:deriv (Δ p m) x=0)
    (hg:fderiv ℝ a.gap (Stream.Rill.pt p x) (Stream.Rill.crosswind p (Stream.Rill.wind p (price p) (-t)),0)=0):
    ∃l:Lift u,∃r>0,∀y,0<y→l.act (Stream.Rill.speedF p (Stream.Rill.wind p (price p) (-t))) y≤ -r*(1+y):=by
  have hp:=w.toSun
  have hw:=w.short
  have hk:=w.scale_pos
  obtain ⟨J,hJ,h₀,hr⟩:=Braid.prepare a.thread hp hx hd
  rw [Stream.Rill.impulse _ hp hx,Braid.speed_eq hp] at hg
  have hb:0<col a.thread.val bias (loc p x):=a.thread.push hp hx hd (Load.light _ 0 1 (by simp))
  have hv:=direction_pos hJ w rfl h₀ hr hb hg
  let σ:=coord p t
  have h₁:σ.2=0:=rfl
  have hs:col a.thread.val (forceDir p σ) (loc p x)=0:=(direction w t).symm ▸ hg
  have hc:Port p (Pitch.rate u) σ:=⟨hp,hw,fun _=>Pitch.rate_cont u,fun _=>Pitch.rate_pos u,hv,h₁⟩
  obtain ⟨L,R,hl,hu,hh,he⟩:=estimate u hJ w rfl h₀ hr hk hw hv h₁ hs
  obtain ⟨c⟩:=hc.create hl hu hh he
  have hj:=Brace.signal u hp hk (convertCord u c w h₁)
  rw [←forceDir,direction w,←Braid.speed_eq hp] at hj
  exact hj
end Zephyr.Slope
end Chambers.Ascend.Dune

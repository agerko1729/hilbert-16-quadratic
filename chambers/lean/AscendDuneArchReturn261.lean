import AscendDuneArchDock261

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

theorem station_home (h:Near f p) (hp:Station p):Balance.Home false f:=by
  let z:=depthW p
  have hz:=depth_bound h.toSun h.angle
  let g:=fun x=>platform z x (size x)
  have hu:Near f (g p.q):=by simpa [g,z,station_chart h.toWeak hp]
  have hv:Near f (g (1/2)):=by
    apply hu.ride (S:=Ioo (1/3:ℝ) 1) isPreconnected_Ioo ⟨hp.1,h.right⟩ (by norm_num)
      _ (fun x hx=>platform_grade hz hx)
    exact fun _ hx=>(platform_reg (size_reg hx.1) ⟨by linarith only [hx.1],hx.2⟩).continuousWithinAt
  let g:=fun x=>platform z x 8
  have hh:Near f (g (1/2)):=by
    change Near f (platform z (1/2) (size (1/2))) at hv
    rw [show size (1/2)=8 by norm_num [size]] at hv
    exact hv
  have hm:Near f (g (1/3)):=by
    apply hh.ride (S:=Icc (1/3:ℝ) (1/2)) isPreconnected_Icc (by norm_num) (by norm_num)
      _ (fun x hx=>platform_eight hz hx)
    exact fun _ hx=>(platform_reg continuousAt_const ⟨by linarith only [hx.1],by linarith only [hx.2]⟩).continuousWithinAt
  exact low hm le_rfl
theorem upper (h:Near f p) (hp:Peak p) (he:Ascend.score p≤0):Balance.Home false f:=by
  obtain ⟨c,hc,he⟩:=up h hp he
  exact station_home hc he
end Arch
end Chambers.Ascend.Dune

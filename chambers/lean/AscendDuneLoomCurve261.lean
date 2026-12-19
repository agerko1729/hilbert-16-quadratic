import AscendDuneLoomMax261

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

namespace Ends
open FourCycles.Saddle
open ChamberFlightConvergence (Shrinks Returns)
open ChamberFlightRadius (euclid)
variable {q:ℕ→Params} {z:ℕ→Plane} {v:ℕ→Base} {r:ℕ→ℝ}

local notation "bp"=>Ascend.base
open Shelf (forcing label)
variable {w:Base} {i:ℝ}

variable {j:ℝ}
namespace Border
variable (h:Border n f p m x i j)
include h

theorem good:Good p:=box_good h.box h.side h.short
theorem lower:LowerHard p:=fun _ _ hg he hy hs=>h.box.back hg he hy hs
theorem top:Top p:=by
  simpa using Channel.shelter (by simpa using h.good) (by simpa using h.lower) h.touch
theorem hy:0<m.2:=h.side.pos.trans_le h.above
theorem heat:0≤p.field.trace m:=by
  rw [Params.mark_trace h.side.hp h.hy h.zero,Params.h]
  have hp:=h.hy
  have he:=sub_nonneg.mpr h.above
  positivity
theorem place:Nonempty (Scene p m):=scene (sky h.side) h.hy h.zero
  ((h.box.cap_zero h.side (fun _ hy=>(h.short _ hy).le) h.zero h.above).2)
theorem track:Tendsto (map p ∘ h.v) atTop (𝓝 (codeP p)):=
  (map_reg p _).continuousAt.tendsto.comp h.field_lim
theorem path:Tendsto (fun n=>(map p (h.v n),h.r n)) atTop (𝓝 (codeP p,x)):=
  h.track.prodMk_nhds h.ray_lim
theorem marks (a:Scene p m):∀ᶠn in atTop,a.mark (map p (h.v n))=h.z n:=by
  have he:0<(a.mark (codeP p)).2:=by rw [a.point];exact h.hy
  filter_upwards [h.track.eventually a.solved,h.track.eventually (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds he))]
    with n hn hu
  simp only [map,Function.comp_apply,Shelf.recover] at hn
  have hg:=(h.data n).toBend.good
  exact hg.toSun.upper_eq hg.pure (h.data n).edge.pos (h.data n).edge.zero hu hn

theorem curvature (he:Cross p m x):deriv (Δ p m) x=0 ∧ i*iteratedDeriv 2 (Δ p m) x≤0:=by
  obtain ⟨a⟩:=h.place
  have hh:AnalyticAt ℝ a.gap (codeP p,x):=(a.reg h.good.toSun he.ray he.zero).1
  have hD:AnalyticAt ℝ a.slope (codeP p,x):=Motion.col_reg hh _
  have hE:AnalyticAt ℝ a.second (codeP p,x):=Motion.col_reg hD _
  have hV:∀ᶠn in atTop,a.slope (map p (h.v n),h.r n)=0 ∧ i*a.second (map p (h.v n),h.r n)≤0:=by
    filter_upwards [h.marks a,h.path.eventually hh.eventually_analyticAt] with n hm hA
    rw [←a.slope_eq hA.differentiableAt,←a.second_eq hA,hm,map,Shelf.recover]
    exact ⟨(h.data n).flat,(h.kind n).le⟩
  rw [a.slope_here hh,a.second_here hh]
  have hc:ContinuousAt (fun u=>i*a.second u) (codeP p,x):=continuousAt_const.mul hE.continuousAt
  exact ⟨tendsto_nhds_unique (hD.continuousAt.tendsto.comp h.path)
    (tendsto_const_nhds.congr' (hV.mono fun _ hh=>hh.1.symm)),
    le_of_tendsto (hc.tendsto.comp h.path) (hV.mono fun _ hh=>hh.2)⟩

theorem begins (hs:Bend p m x) {a:Scene p m}{k:Fold a x}(r:Road k.value (codeP p)) (s b:ℝ):
    ∀ᶠj in atTop,Jointly n f (pointP r s b (h.v j,0)) (spot r s b (h.v j,0)) (heightP r s b (h.v j,0)):=by
  filter_upwards [h.path.eventually (k.root hs),h.track.eventually r.same,
    h.path.eventually ((a.reg h.good.toSun hs.edge.ray hs.edge.zero).1.eventually_analyticAt),
    h.path.eventually k.unique,h.marks a] with n hh he hr hk hm
  have hw:=h.data n
  have hh:k.value (map p (h.v n))=0:=hh (h.z n) (by simpa [map] using hw.toBend)
  have he:routeP r s b (h.v n,0)=map p (h.v n):=by unfold routeP;rw [restart _ hh];exact he
  have ht:k.turn (map p (h.v n))=h.r n:=by
    apply hk
    rw [←a.slope_eq hr.differentiableAt,hm,map,Shelf.recover];exact hw.flat
  rw [realize,spot,heightP,he,hm,ht,map,Shelf.recover];exact hw
end Border
end Ends
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune

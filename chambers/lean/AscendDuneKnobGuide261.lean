import AscendDuneKnobIsles261
import AscendDuneKnobCone261
import AscendDuneKnobBar261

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

namespace Stitch
open Ends (Border)
local notation "bp"=>Ascend.base
local notation "turn"=>Channel.turn
local notation "duration"=>Channel.duration
variable {i :ℝ}

namespace Knob
open scoped ContDiff
open FlatSheet (axis coords signs Mark)
open Shelf (grade label forcing)
variable (a:Mark p) (H:Signed (field (model p)) (vertex p)) {u:Point}
local notation "oP" => Joint.loc

variable {b:ℝ}
structure Guide (b:ℝ) (v:Point):Prop where
  force:col (normGap a H) (lead (fit p v.2) b) v<0
  keep:0<min 0 (κ (fit p v.2)*p.q^2/(fit p v.2).direction.A)+A v*(b*Shelf.scale p (A v))
  floor:sunken (fit p v.2)≤v.2.2.1→E<L p v
theorem guide (j:Pointed f p i) (hb:0<b):∀ᶠu in 𝓝 (loc p 0),Guide (E:=j.E) a H b u:=by
  let z:=loc p 0
  let F:=fun u:Point=>fit p u.2
  have hs:0<room p p.A:=Ends.room_high j.side j.high j.box.radius.le
  have hY:0<p.direction.A:=Y_wide_first j.box
  have he:F z=p:=rfl
  have hq:=j.side.left
  have hp:0<(loc p 0).2.1:=j.side.pos
  have hA:0< (F z).direction.A:=hY
  have hD:ContinuousAt (fun u=>(F u).direction.A) z:=by
    simp only [F,fit,Params.direction,Params.k,z];fun_prop (disch:=positivity)
  have hk:ContinuousAt (fun u=>κ (F u)) z:=by
    simp only [F,κ,fit,Params.R,Params.xNull,z];fun_prop (disch:=positivity)
  have hX:ContinuousAt (fun u=>Bautin.Sky.Press.V (F u)) z:=by
    simp only [F,Bautin.Sky.Press.V,Params.direction,b₀,lam,Params.t,fit,z];fun_prop (disch:=positivity)
  have hO:ContinuousAt (fun u=>Shelf.scale p (A u)) z:=
    (Shelf.scaleD j.side hs).continuousAt.comp_of_eq AC.continuousAt rfl
  have hS:ContinuousAt (fun u=>lead (F u) b) z:=by
    change ContinuousAt (fun u=>((0:ℝ),(-1/(F u).direction.A) • Bautin.Sky.Press.V (F u)) +(-b*Shelf.scale p (A u)) • shear) z
    fun_prop (disch:=positivity)
  have hT:ContinuousAt (fun u=>col (normGap a H) (lead (F u) b) u) z:=
    ((norm_reg a H).contDiffAt (n:=1)).continuousAt_fderiv one_ne_zero |>.clm_apply hS
  let R:=fun u=>min 0 (κ (F u)*p.q^2/(F u).direction.A)+A u*(b*Shelf.scale p (A u))
  have hR:ContinuousAt R z:=by have hC:=AC.continuousAt (x:=z);unfold R;fun_prop (disch:=positivity)
  have hr:0<R z:=by
    have hv:κ p=0:=by simp [κ,j.rest.flat]
    unfold R;rw [he,hv]
    simpa [A,z,loc,Ascend.base] using mul_pos j.side.pos (mul_pos hb (Shelf.scale_pos p p.A))
  have hu:∀ᶠu in 𝓝 z,sunken (fit p u.2)≤u.2.2.1→j.E<L p u:=by
    rcases le_or_gt (sunken p) p.e with hh|hh
    · exact ((LC (v:=z) j j.box.radius.le).eventually_mem (Ioi_mem_nhds (j.both hh))).mono fun _ hu _=>hu
    filter_upwards [((continuousAt_snd (p:=z)).snd.fst).eventually_mem (Iio_mem_nhds hh)] with u hu he
    exact (hu.not_ge he).elim
  filter_upwards [hT.eventually_mem (Iio_mem_nhds (drive a H j hb)),hR.eventually_mem (Ioi_mem_nhds hr),hu]
    with u hu hR hE
  exact ⟨hu,hR,hE⟩

theorem offers (j:Pointed f p i):
    ∃b>0,Increasing p b ∧ ∀ᶠu in 𝓝 (loc p 0),Guide (E:=j.E) a H b u ∧ NearBy p b u ∧ ∀ᶠv in 𝓝 u,Isles a H v:=by
  obtain ⟨b,hb,hB⟩:=band j
  exact ⟨b,hb,hB b ⟨hb.le,le_rfl⟩,(guide a H j hb).and ((nearBy j hb).and (isles a H j).eventually_nhds)⟩

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

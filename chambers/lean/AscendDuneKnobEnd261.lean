import AscendDuneKnobGate261
import AscendDuneKnobHub261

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

local notation "htP"=>Ascend.height
variable {a H}{b:ℝ}{S:Set Point}{v:Point}
local notation "coreS"=>_root_.interior

variable {m:Plane} {c:Scene (fit p u.2) m} {k:Fold c u.1} (r:Road k.value (codeP (fit p u.2)))
theorem begins (s:ℝ) (h:Bend (fit p u.2) m u.1):
    ∀ᶠz:Point in 𝓝 u,(∃v,Jointly 1 f (fit p z.2) v z.1)→
      Jointly 1 f (pointP r (-1) s (z.2,0)) (spot r (-1) s (z.2,0)) (heightP r (-1) s (z.2,0)):=by
  let q:=fit p u.2
  have ht:Tendsto (fun z:Point=>map q z.2) (𝓝 u) (𝓝 (codeP q)):=
    (map_reg q _).continuousAt.tendsto.comp continuousAt_snd.tendsto
  have hp:=ht.prodMk_nhds (continuousAt_fst (p:=u)).tendsto
  have hy:0<(c.mark (codeP q)).2:=c.point.symm ▸ h.edge.pos
  filter_upwards [hp.eventually (k.root h),ht.eventually r.same,hp.eventually ((c.reg h.good.toSun h.edge.ray h.edge.zero).1.eventually_analyticAt),
    hp.eventually k.unique,ht.eventually c.solved,ht.eventually (c.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy))]
    with z hh he hr hk hm hy ⟨v,hv⟩
  have hw:Jointly 1 f (fit q z.2) v z.1:=hv
  have hh:k.value (map q z.2)=0:=hh _ (by simpa [map] using hw.toBend)
  have he:routeP r (-1) s (z.2,0)=map q z.2:=by unfold routeP;rw [restart _ hh];exact he
  have hG:=hw.toBend.good
  have hM:c.mark (map q z.2)=v:=hG.toSun.upper_eq hG.pure hw.edge.pos hw.edge.zero hy (by simpa [map] using hm)
  have ht:k.turn (map q z.2)=z.1:=by
    apply hk
    rw [←c.slope_eq hr.differentiableAt,hM,map,Shelf.recover];exact hw.flat
  rw [realize,spot,heightP,he,hM,ht,map,Shelf.recover];exact hw

theorem follows {z:Point} (hs:s∈Icc (-b) 0) (ht:0≤t):Cone p b (advance r s (z.2,t)) z:=by
  have ha:A (advance r s (z.2,t))=A z-t:=by
    change (pointP r (-1) s (z.2,t)).A=z.2.1-t
    rw [Loom.rises];ring
  have he:L p (advance r s (z.2,t))=L p z+s*t:=moved r (z.2,t)
  refine ⟨by rw [ha];exact sub_le_self _ ht,by rw [he];exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hs.2 ht),?_⟩
  rw [B,B,he,ha];linarith only [mul_le_mul_of_nonneg_right hs.1 ht]

theorem impossible {j:Pointed f p (-1)} (h:Basin j a H b S v):False:=by
  obtain ⟨u,hu,hM⟩:=h.minimum
  obtain ⟨hv,hs,hR⟩:=h.hub hu
  obtain ⟨hG,hB,hV⟩:=h.offer _ (h.inner hu)
  obtain ⟨c⟩:=bend_scene hs
  obtain ⟨k⟩:=fold hs c
  obtain ⟨r⟩:=road (k.reg hs) (k.passes hs).ne'
  obtain ⟨s,hS,hW⟩:=passage r hG hV hs hR hv h.size (LC j hB.small.le)
  obtain ⟨T,hT,hP⟩:=Motion.duration hW
  have ht:A u<A u+T:=lt_add_of_pos_right _ hT
  obtain ⟨z,hz,hr,hQ,hh⟩:=((mem_closure_iff_frequently.mp hu).and_eventually
    ((begins (f:=f) r s hs).and (continuousAt_snd.eventually hP |>.and
      (AC.continuousAt.eventually_mem (Iio_mem_nhds ht))))).exists
  have hJ:=Loom.ride r (hr hz.2.2.2) (fun _ h=>(hQ _ h).1) T ⟨hT.le,le_rfl⟩
  let w:=advance r s (z.2,T)
  have hp:=hQ T ⟨hT.le,le_rfl⟩
  have hL:w∈h.land:=⟨hp.2.1,(follows r hS hT.le).trans hz.2.1,hp.2.2 hz.2.2.1,_,hJ⟩
  have he:=hM _ hL
  change A u≤(pointP r (-1) s (z.2,T)).A at he
  rw [Loom.rises] at he
  change A z<A u+T at hh
  unfold A at he hh
  linarith only [he,hh]
theorem none (j:Pointed f p i):False:=by
  obtain ⟨a⟩:=FlatSheet.exists_mark j.focus j.side
  obtain ⟨H⟩:=(FlatSheet.focus_trace j.focus).sectionFlow
  have he:=side_neg j a H
  subst i
  obtain ⟨_,_,_,h⟩:=basin j a H
  exact impossible h
end Knob
end Stitch
end Loom
end Arc

theorem ordered:Ordered 1 false true:=Arc.Loom.Stitch.ordered (fun _ _ _ h=>(Arc.Loom.Stitch.Knob.none h).elim)
end Arch

end Chambers.Ascend.Dune

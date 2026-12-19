import AscendDunePondFloor261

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

open Stitch.Knob
open FlatSheet (axis coords signs Mark)
open Shelf (grade label forcing)
variable (a:Mark p) (H:Signed (field (model p)) (vertex p))
local notation "htP"=>Ascend.height
theorem good_center (h:Up p):Good p:=by simpa [h.start] using h.good (x:=p.A) ⟨h.tall.le,le_rfl⟩
theorem isles (j:Up p):∀ᶠu in 𝓝 (loc p 0),Isles a H u:=by
  have hk:Good (param (codeP p)):=by simpa using good_center j
  have hV:Tendsto (fun u:Point=>map p u.2) (𝓝 (loc p 0)) (𝓝 (codeP p)):=
    (map_reg p _).continuousAt.tendsto.comp continuousAt_snd.tendsto
  obtain ⟨s,hs,hS⟩:=a.quintic_high j.flat j.short
  have hB:=(continuousAt_snd (p:=loc p 0)).eventually hS
  have hM:∀ᶠu in 𝓝 (loc p 0),0<FlatSheet.M (a.gap H) (signs p u.2 u.1):=
    (signT a).eventually ((FlatSheet.M_smooth (a.smooth H) 1).continuousAt.eventually_mem (Ioi_mem_nhds (a.margin_positive H)))
  filter_upwards [(norm_reg a H).eventually_analyticAt,(matched a H).eventually_nhds,
    (Stitch.Knob.project a).eventually (matched a H),Stitch.Knob.height a H j.short,hM,hB,(Stitch.Knob.project a).eventually hB,
    (continuousAt_fst (p:=loc p 0)).eventually_mem (Iio_mem_nhds hs),hV.eventually hk.near,
    (projT (p:=p)).eventually a.sheet_mark] with u hD hh hG h₀ hM hT hU hu hk hF
  rw [map,Shelf.recover] at hk
  have hw:=larger_fit (u:=u.2) j.side hk.pos
  refine ⟨hD,hh,?_,?_,hw,hk,hT.1,hT.2.1,⟨s,hs,hu,hT.2.2⟩⟩
  · intro hx he hz
    by_contra! hd
    let q:=Ascend.sheet p (Stitch.Knob.proj u.2)
    have hr:LargerSide q:=larger_fit j.side hk.pos
    have hQ:Focused q:=hF.1
    have hK:0≤Ascend.score q:=by rw [←Shelf.grade_eq hQ];exact hd
    have he':normGap a H (Stitch.Knob.root p u)≤0:=by
      rw [Stitch.Knob.jump] at hz
      linarith only [hz,mul_nonneg he hM.le]
    have hL:rawGap a (Stitch.Knob.root p u)≤0:=by rw [hG hx];exact mul_nonpos_of_nonneg_of_nonpos hx.le he'
    change Δ q (a.map (liftSheet p (Stitch.Knob.proj u.2))) u.1≤0 at hL
    have hh:Duets.Stem q (a.map (liftSheet p (Stitch.Knob.proj u.2))) s ∧ 0<Δ q (a.map (liftSheet p (Stitch.Knob.proj u.2))) s:=hU.2.2
    rw [hF.2] at hh hL
    exact (Stitch.Knob.clear (anchor hQ hr) hr.theta hK ⟨hx,hu.le⟩ hh.1 hh.2).not_ge hL
  intro hx hz
  exact (mul_eq_zero.mp ((h₀ hx).symm.trans hz)).resolve_right hM.ne'

end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune

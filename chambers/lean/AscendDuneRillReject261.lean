import AscendDuneRillCue261
import AscendDuneRillCanvas261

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

variable {u:Base} {i:Plane} {B:ℝ} {d:Base}
theorem strike (h:Least f c i B u) (he:p=body c u) (hb:bud f p x) (hd:Cue p i B d)
    (hj:Pass f p x (crosswind p d))
    (hs:∀ᶠt in 𝓝[>] (0:ℝ),∃m y R,Ascend.Dip (body p (line p d t)) m y R):False:=by
  have hp:Good p:=he.symm ▸ h.good
  have hg:Guard p i:=he.symm ▸ h.guard
  have hB:total p≤B:=by rw [he,b_val h.good.toSun];exact h.bound.2.1.2
  have h₀:Good (param (street p d 0)):=by simpa [street_zero hp.toSun]
  have hv:∀ᶠt in 𝓝[>] (0:ℝ),Good (param (street p d t)):=
    (((street_reg p d).continuous.continuousAt.eventually h₀.near).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,⟨m,y,R,he'⟩,⟨hU,hV⟩,hg,ht⟩:=(hs.and ((hd.goes hp.toSun hg hB).and (hv.and (hj.transport hb)))).exists
  have hc:body p (line p d t)=body c (line p d t):=by rw [he,bind]
  rw [←street_eq hp.toSun] at ht
  have hT:Touch 2 false f (codeP (body p (line p d t))):=by rw [record];exact ht
  have hG:Good (body p (line p d t)):=hg
  exact h.forbid (show better (body c u) B (line p d t) from he ▸ hU) (hc ▸ hG) (hc ▸ hV) (hc ▸ he') (hc ▸ hT)
theorem regular_tuck (h:Good p) (hx:Cross p m x) (a:Scene p m)
    (hv:fderiv ℝ a.gap (pt p x) (crosswind p d,0)<0):Tuck a x (crosswind p d):=by
  filter_upwards [decrease_near ((a.reg h.toSun hx.ray hx.zero).1.contDiffAt (n:=2)) hv] with z hz ht _ he
  exact (hz ht).trans_eq he
theorem reject (h:Least f c i B u) (he:p=body c u) (hb:bud f p x) (hx:Cross p m x):False:=by
  have hp:Good p:=he.symm ▸ h.good
  have hg:Guard p i:=he.symm ▸ h.guard
  have hr:Rule p i B:=he.symm ▸ h.risk
  have hw:Narrow p:=he.symm ▸ h.slim.toNarrow
  obtain ⟨s,hd,hO,hP⟩:=regular hp hw hr hg hx (hb.flat hp hx) (hb.cusp hp hx.zero hx.pos (.inr hx.ray.pos))
  obtain ⟨a⟩:=scene hp.toSun hx.pos hx.zero ((determinant ..).trans_gt (hp.pure _ ((evalu ..).symm.trans hx.zero)))
  let d:=wind p s 0
  let v:=crosswind p d
  have ht:Tuck a x v:=regular_tuck hp hx a (hP a)
  have hc:=canvas a hp hx.zero hw.turn hx.pos hx.ray.pos.le (fun he=>(hx.ray.pos.ne' he).elim) hO
  apply strike h he hb hd (ht.pass hc (hd.retain hp.toSun))
  have hT:Tendsto (fun t:ℝ=>(pt p x,t)) (𝓝[>] 0) (𝓝 (pt p x,0)):=tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [hT.eventually ht,((shift_lim v (pt p x)).comp hT).eventually hc,eventually_mem_nhdsWithin] with t hu hc hpos
  have hv:shift v (pt p x) t=(street p d t,x):=by
    rw [street_eq hp.toSun];simp [shift,pt,v]
  have h₀:a.gap (pt p x)=0:=by simp only [pt,Scene.here];exact sub_eq_zero.mpr hx.fix
  have he:=hu hpos hx.ray.pos h₀
  change Canvas a (shift v (pt p x) t) at hc
  change a.gap (shift v (pt p x) t)<0 at he
  rw [hv] at he hc
  obtain ⟨R,hR⟩:=hc.2.2.2.2 hx.ray.pos he
  exact ⟨_,_,R,hR⟩

end Stream.Rill
end Chambers.Ascend.Dune

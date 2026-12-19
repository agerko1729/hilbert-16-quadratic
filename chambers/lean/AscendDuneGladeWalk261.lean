import AscendDuneGladePress261
import AscendDuneGladeSpeed261
import AscendDuneChannelDeck261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Arch.Arc.Loom (Scene Fold Road route)
open Motion (col)
open Joint (loc)
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m} {k:Fold a x} (r:Road k.value (codeP p)) {v:Plane}
variable {u:Shelf.Site} {w:Shelf.Site×ℝ}


open Arch.Arc.Loom (touch_closed)
theorem top (h:Facet p m x) (hs:p.field.trace m<0) (ht:Touch 2 true f (codeP p)):Top p:=by
  obtain ⟨P,k⟩:=rail h.toGood h.angle hs h.edge
  have hh:LowerHard p:=fun _ _=>k.toCold.back
  simpa using Channel.shelter (by simpa using h.toGood) (by simpa using hh) ht
theorem safety (h:Facet p m x) (hs:p.field.trace m<0) (he:¬Nonempty (Bautin.Sky.Flight p.flipped)):
    ¬circuit (model p):=fun hc=>(h.toSun.emits h.pure hc).elim (inactive h.toGood h.angle hs h.edge h.flat) he

def travel (v:Plane) (u:Shelf.Site) (t:ℝ):=point r v (u,t)
def seat (v:Plane) (u:Shelf.Site) (t:ℝ):=spot r v (u,t)
def reach (v:Plane) (u:Shelf.Site) (t:ℝ):=size r v (u,t)
def TrackPin (f:Coeff) (v:Plane) (u:Shelf.Site) (t:ℝ):=
  Pin f (travel r v u t) (seat r v u t) (reach r v u t)
structure Pass (v:Plane) (u:Shelf.Site) (T:ℝ):Prop where
  edge:∀t∈Icc 0 T,Facet (travel r v u t) (seat r v u t) (reach r v u t)
  slide:∀t∈Icc 0 T,ContinuousAt (place r v) (u,t)
  cold:∀t∈Ioc 0 T,(travel r v u t).field.trace (seat r v u t)<0
  light:∀t∈Ioc 0 T,(∀s∈Ioo 0 t,Top (travel r v u s)) → ¬Nonempty (Bautin.Sky.Flight (travel r v u t).flipped)
theorem stamp (u:Shelf.Site) (t:ℝ):pt (travel r v u t) (reach r v u t)=place r v (u,t):=by
  simp [pt,travel,point,reach,place]
variable {r} {T:ℝ}
theorem Pass.at (h:Pass r v u T) (ht:t∈Ioc 0 T) (hu:Touch 2 true f (codeP (travel r v u t)))
    (hg:∀s∈Ioo 0 t,Top (travel r v u s)):TrackPin r f v u t:=by
  let k:=h.edge t (Ioc_subset_Icc_self ht)
  exact ⟨⟨k.toGood,k.angle,h.cold _ ht,k.edge,k.flat.ge⟩,safety k (h.cold _ ht) (h.light _ ht hg),k.flat,hu⟩
theorem Pass.holds (h:Pass r v u T) (hh:TrackPin r f v u 0):∀t∈Icc 0 T,TrackPin r f v u t:=by
  have hc t (ht:t∈Icc 0 T):ContinuousAt (fun s=>pt (travel r v u s) (reach r v u s)) t:=by
    simp only [stamp]
    exact (h.slide _ ht).comp (continuousAt_const.prodMk continuousAt_id)
  apply Duets.forever hh
  · intro t ht hj
    have hs:Pin f (travel r v u t) (seat r v u t) (reach r v u t):=hj
    filter_upwards [(hc _ ht).eventually hs.near] with s hs hS
    simp only [pt,Shelf.recover] at hs
    exact hs _ (h.edge _ hS)
  intro t ht hj
  have hv:∀ᶠs in 𝓝[<] t,Touch 2 true f (codeP (travel r v u s)):=by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    exact (hj _ (Ioo_subset_Ico_self hs)).touch
  have hQ:= (touch_closed 2 true f).mem_of_tendsto
    ((hc _ (Ioc_subset_Icc_self ht)).fst.tendsto.mono_left nhdsWithin_le_nhds) hv
  exact h.at ht hQ fun s hs=>top (h.edge s ⟨hs.1.le,hs.2.le.trans ht.2⟩) (h.cold s ⟨hs.1,hs.2.le.trans ht.2⟩)
    (hj _ (Ioo_subset_Ico_self hs)).touch

end Glade

end Chambers.Ascend.Dune

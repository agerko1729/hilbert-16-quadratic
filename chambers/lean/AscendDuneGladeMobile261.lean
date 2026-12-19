import AscendDuneGladeParallel261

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


open Arch.Arc.Loom (scene road)
def Found (f:Coeff) (b M:ℝ) (u:Angle):=∃p m x,Pin f p m x∧angles p=u∧Free b p∧Gap p<M
def site (u:Angle) (y:ℝ):Shelf.Site:=(u.1,u.2,y,0)
theorem entrance (u:Angle):angles (param (r.inv (site u p.e)))=u:=by
  exact congrArg (fun z=>(z.1,z.2.1)) (r.key_eq (site u p.e))
theorem roots (h:Pin f p m x):
    ∀ᶠu in 𝓝 (route k.value (codeP p)),u.2.2.2=0 →
      Pin f (param (r.inv u)) (a.mark (r.inv u)) (k.turn (r.inv u)):=by
  have hd:Tendsto r.inv (𝓝 (route k.value (codeP p))) (𝓝 (codeP p)):=by simpa only [r.origin] using r.smooth.continuousAt.tendsto
  have hs:Tendsto k.pair (𝓝 (codeP p)) (𝓝 (codeP p,x)):=by simpa only [k.seed] using k.pair_reg.continuousAt.tendsto
  filter_upwards [r.value,hd.eventually (nearby k h.facet),(hs.comp hd).eventually h.near] with u hv hb hn he
  exact hn _ (hb (hv.trans he))
theorem mobile (h:Pin f p m x) (hb:Free b p) (ht:Gap p<t):∀ᶠu in 𝓝 (angles p),Found f b t u:=by
  obtain ⟨a⟩:=scene h.toSun h.edge.pos h.edge.zero (good_det (enclosed_good h.edge.surrounds h.edge.zero))
  obtain ⟨k⟩:=fold h.facet a
  obtain ⟨r⟩:=road (regular k h.facet) (passes k h.facet).ne'
  let g:=fun u=>site u p.e
  have he:g (angles p)=route k.value (codeP p):=by unfold route;rw [zero k h.facet];rfl
  have hg:Tendsto g (𝓝 (angles p)) (𝓝 (route k.value (codeP p))):=by
    rw [←he];exact (show Continuous g by unfold g site;fun_prop).tendsto _
  have hd:Tendsto r.inv (𝓝 (route k.value (codeP p))) (𝓝 (codeP p)):=by simpa only [r.origin] using r.smooth.continuousAt.tendsto
  have hS:Sun (param (codeP p)):=by simpa using h.toSun
  have hL:= (gap_cont hS).eventually_mem (Iio_mem_nhds (show Gap (param (codeP p))<t by simpa))
  filter_upwards [hg.eventually (roots r h),(hd.comp hg).eventually (hb.near h.toSun),(hd.comp hg).eventually hL]
    with u hk hB hL
  let j:=hk rfl
  exact ⟨_,_,_,j,entrance r u,hB j.toSun,hL⟩
theorem Found.near {i:Angle} (h:Found f b t i):∀ᶠu in 𝓝 i,Found f b t u:=by
  obtain ⟨p,_,_,hk,rfl,hb,ht⟩:=h
  exact mobile hk hb ht

end Glade

end Chambers.Ascend.Dune

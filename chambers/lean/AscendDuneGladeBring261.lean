import AscendDuneGladeWalk261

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
def Ice (p:Params):=p.R p.A≤0
theorem Pin.ice (h:Pin f p m x):Ice p:=h.toEdge.rail.choose_spec.front.le
theorem BasePoint.ice (h:BasePoint p m):Ice p:=by
  rw [Ice,Stream.start h.toSun]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.box.1) (add_pos zero_lt_one h.pos).le
theorem bring (h:Facet p m x) (hd:bud f p x) (he:Ice p)
    (hh:∀ᶠu in 𝓝 (codeP p),Ice (travel r v u 0) → Pass r v u t):
    ∀s∈Ioc 0 t,TrackPin r f v (codeP p) s:=by
  have h₀:Pass r v (codeP p) t:=hh.self_of_nhds (by simpa [travel,begin r h])
  have hz:∃ᶠw in 𝓝 (pt p x),w∈land f:=mem_closure_iff_frequently.mp hd
  have hu:∃ᶠu in 𝓝 (codeP p),∀s∈Icc 0 t,TrackPin r f v u s:=by
    apply (continuousAt_fst (p:=pt p x)).frequently
    apply (hz.and_eventually ((begins r (v:=v) (f:=f) h).and (continuousAt_fst.eventually hh))).mono
    rintro z ⟨⟨j,hj⟩,hb,hQ⟩
    obtain ⟨he,hs,hr⟩:=hb j hj
    have hm:TrackPin r f v z.1 0:=by simpa [TrackPin,travel,seat,reach,he,hs,hr]
    exact (hQ hm.ice).holds hm
  have hT:∀s∈Icc 0 t,Touch 2 true f (codeP (travel r v (codeP p) s)):=by
    intro s hs
    have hc:ContinuousAt (fun u=>codeP (travel r v u s)) (codeP p):=by
      simp only [travel,point,Shelf.record]
      exact (h₀.slide _ hs).fst.comp (f:=fun u=>(u,s)) (x:=codeP p) (continuousAt_id.prodMk continuousAt_const)
    have hv:∃ᶠu in 𝓝 (codeP (travel r v (codeP p) s)),Touch 2 true f u:=
      hc.frequently (hu.mono fun _ hj=>(hj s hs).touch)
    exact (touch_closed 2 true f).closure_subset (mem_closure_iff_frequently.mpr hv)
  intro s hs
  apply h₀.at hs (hT s (Ioc_subset_Icc_self hs))
  intro i hi
  have hj:i∈Ioc 0 t:=⟨hi.1,hi.2.le.trans hs.2⟩
  exact top (h₀.edge _ (Ioc_subset_Icc_self hj)) (h₀.cold _ hj) (hT _ (Ioc_subset_Icc_self hj))

theorem boxTime {Q:Shelf.Site×ℝ→Prop} (h:∀ᶠw in 𝓝 (u,(0:ℝ)),Q w):
    ∃T>0,∀ᶠz in 𝓝 u,∀s∈Icc 0 T,Q (z,s):=by
  obtain ⟨R,hR,hV⟩:=prod_radius h
  obtain ⟨T,hT,ht⟩:=exists_between hR
  refine ⟨T,hT,hV.mono fun z hz s hs=>hz s ?_⟩
  rw [abs_of_nonneg hs.1];exact hs.2.trans_lt ht
theorem shrink_time {T:ℝ} (h:0<T) {Q:ℝ→Prop} (hu:∀t∈Ioc 0 T,Q t):
    ∀ᶠt in 𝓝[>] (0:ℝ),Q t:=by
  filter_upwards [Ioc_mem_nhdsGT h] with t ht
  exact hu _ ht

end Glade

end Chambers.Ascend.Dune

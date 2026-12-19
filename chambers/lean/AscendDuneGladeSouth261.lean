import AscendDuneGladeParallel261
import AscendDuneGladeBring261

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


local notation "minus"=>((0,-1):Plane)
theorem descend_path (h:Facet p m x) (hc:p.R p.A<0):∃T>0,
    ∀ᶠu in 𝓝 (codeP p),Pass r minus u T ∧ StrictMonoOn (fun t=>(travel r minus u t).j) (Icc 0 T):=by
  have hs:Sun (param (codeP p)):=by simpa using h.toSun
  have hc:(param (codeP p)).R (param (codeP p)).A<0:=by simpa
  have hj:0<(speed r minus (codeP p,0)).2.2:=by rw [straight r h];simpa using ratio_pos a h
  have hv:∀ᶠw in 𝓝 (codeP p,0),Facet (point r minus w) (spot r minus w) (size r minus w) ∧
      ContinuousAt (place r minus) w∧ (point r minus w).R (point r minus w).A<0∧
      DifferentiableAt ℝ (action r minus) w ∧ 0<(speed r minus w).2.2:=by
    filter_upwards [faces_near r (v:=minus) h,(close r (v:=minus) h).eventually_analyticAt,
      (swim r (v:=minus) h).eventually ((rise_cont hs).eventually_mem (Iio_mem_nhds hc)),
      (motion r (v:=minus) h).eventually_analyticAt,(speed_reg r (v:=minus) h).snd.snd.eventually_mem (Ioi_mem_nhds hj)]
      with w hw hy he hd hv
    exact ⟨hw,hy.continuousAt,he,hd.differentiableAt,hv⟩
  obtain ⟨T,hT,hV⟩:=boxTime hv
  refine ⟨T,hT,?_⟩
  filter_upwards [hV] with u hu
  have hm:StrictMonoOn (fun t=>(travel r minus u t).j) (Icc 0 T):=increasing
    (j:=fun t=>(speed r minus (u,t)).2.2) (fun t ht=>⟨(speedD r (hu _ ht).2.2.2.1).snd.snd,(hu _ ht).2.2.2.2⟩)
  refine ⟨⟨fun _ ht=>(hu _ ht).1,fun _ ht=>(hu _ ht).2.1,?_,?_⟩,hm⟩
  · intro t ht
    obtain ⟨he,_,hh,_⟩:=hu _ (Ioc_subset_Icc_self ht)
    exact he.toGood.heat (b:=true) he.edge.pos he.edge.zero hh
  rintro t ht hL ⟨j⟩
  obtain ⟨s,hs,hst⟩:=exists_between ht.1
  have hS:s∈Icc 0 T:=⟨hs.le,hst.le.trans ht.2⟩
  let k:Facet (travel r minus u s) (seat r minus u s) (reach r minus u s):=(hu _ hS).1
  have hU:= (fixed r (u:=u) s t).warmer k.pos (less_e r hst) (hm hS (Ioc_subset_Icc_self ht) hst)
  exact Arch.Arc.Loom.Wall.empty k.toGood k.angle (hL _ ⟨hs,hst⟩) ⟨hU.roof (k.toSun.large k.angle).mirror j⟩

include r in
theorem south (h:Facet p m x) (hc:p.R p.A<0) (hb:Guard b p) (hj:Gap p<t) (hf:bud f p x):
    ∃c m x,Pin f c m x ∧ angles p=angles c ∧ Free b c ∧ Gap c<t:=by
  obtain ⟨T,hT,hU⟩:=descend_path r h hc
  have hh:=bring r h hf hc.le (hU.mono fun _ h _=>h.1)
  have hs:Sun (param (codeP p)):=by simpa using h.toSun
  have hj:Gap (param (codeP p))<t:=by simpa
  have hd:ContinuousAt (fun t:ℝ=>(codeP p,t)) 0:=by fun_prop
  have hu:=((swim r (v:=minus) h).comp hd).eventually ((gap_cont hs).eventually_mem (Iio_mem_nhds hj))
  obtain ⟨s,hs,hj⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioc 0 T from Ioc_mem_nhdsGT hT).and
    (hu.filter_mono nhdsWithin_le_nhds)).exists
  let c:=travel r minus (codeP p) s
  have hv:travel r minus (codeP p) 0=p:=begin r h
  have he:Fixed p c:=hv ▸ fixed r 0 s
  have hL:c.e<p.e:=hv ▸ less_e r hs.1
  have hM:p.j<c.j:=by
    have hJ:=hU.self_of_nhds.2 ⟨le_rfl,hT.le⟩ (Ioc_subset_Icc_self hs) hs.1
    change (travel r minus (codeP p) 0).j<c.j at hJ
    rwa [hv] at hJ
  exact ⟨c,_,_,hh _ hs,he.eq,he.more hb hL hM,hj⟩

end Glade

end Chambers.Ascend.Dune

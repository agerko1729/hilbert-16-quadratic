import AscendDuneGladeMobile261
import AscendDuneGladeEast261
import AscendDuneGladeSouth261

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
local notation "plus"=>((0,1):Plane)
include r in
theorem north (h:Pin f p m x) (hb:Free b p):Found f b (Gap p) (angles p):=by
  let g:=travel r plus (codeP p)
  have he:g 0=p:=begin r h.facet
  have hd:HasDerivAt (fun t=>(g t).j-p.j) (speed r plus (codeP p,0)).2.2 0:=
    (speedD r (motion r h.facet).differentiableAt).snd.snd.sub_const _
  have hh: (speed r plus (codeP p,0)).2.2<0:=by rw [straight r h.facet];simpa using ratio_pos a h.facet
  have hj:=after_neg hd hh (by rw [he,sub_self])
  have ht:ContinuousAt (fun s:ℝ=>(codeP p,s)) 0:=by fun_prop
  have hP:=((swim r (v:=plus) h.facet).comp ht).eventually (hb.near h.toSun)
  have hc:Tendsto (fun s:ℝ=>path plus (codeP p,s)) (𝓝 0) (𝓝 (route k.value (codeP p))):=by
    rw [←path_zero (v:=plus) (zero k h.facet)]
    exact (paths plus).continuous.continuousAt.tendsto.comp ht
  obtain ⟨t,hj,hu,hp⟩:=(hj.and (((hc.eventually (roots r h)).and hP).filter_mono nhdsWithin_le_nhds)).exists
  have hv:TrackPin r f plus (codeP p) t:=hu rfl
  have hk:Fixed p (g t):=he ▸ fixed r 0 t
  exact ⟨_,_,_,hv,hk.eq.symm,hp hv.toSun,hk.less h.toSun hv.toSun (sub_neg.mp hj)⟩
theorem opened (w:BasePoint p m) (h:Facet p m x) (hc:0<p.α) (hb:Guard b p) (hB:b<1)
    (hf:bud f p x) (hL:Gap p≤t) (hU:highGap p<t):Found f b t (angles p):=by
  obtain ⟨a⟩:=scene w.toSun h.edge.pos h.edge.zero w.positive
  obtain ⟨k⟩:=fold h a
  obtain ⟨r⟩:=road (regular k h) (passes k h).ne'
  rcases hL.lt_or_eq with hL|rfl
  · have hh:p.R p.A<0:=by rw [Stream.start w.toSun];exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (add_pos zero_lt_one w.pos)
    obtain ⟨_,_,_,hj,hv,hb,ht⟩:=south r h hh hb hL hf
    exact ⟨_,_,_,hj,hv.symm,hb,ht⟩
  obtain ⟨hB,hF⟩:=w.ample hB hU.le
  have hn:Pin f p m x:=⟨⟨h.toGood,h.angle,w.cold hc,h.edge,h.flat.ge⟩,safety h (w.cold hc) hF,h.flat,hf.touch⟩
  exact north r hn hB
theorem forward (w:BasePoint p m) (h:Facet p m x) (hc:p.α=0) (hB:b<1)
    (hf:bud f p x) (hL:Gap p≤t) (hy:p.A<y):∃z∈Ioo p.A y,Found f b t ((p.q,p.C),z):=by
  obtain ⟨a⟩:=scene w.toSun h.edge.pos h.edge.zero w.positive
  obtain ⟨k⟩:=fold h a
  obtain ⟨r⟩:=road (regular k h) (passes k h).ne'
  obtain ⟨c,m,x,hj,hq,hc,ha,hb,ht⟩:=east r w h hc hB hf hy
  exact ⟨c.A,ha,c,m,x,hj,by simp [angles,hq,hc],hb,ht.trans_le hL⟩

end Glade

end Chambers.Ascend.Dune

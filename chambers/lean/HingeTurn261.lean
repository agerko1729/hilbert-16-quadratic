import HingeSail261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Wheel (Guard RegularRim inner rim)
open Wheel.Wash (peg circle recenter)
open FourCycles Confinement One.Stable
variable {K G:Set Plane}
open Ascend (hits)
open Rock (D Switch)
open Ascend.Basin.Vale (passes passage)
variable {l a b u:ℝ}
/-- The two-change interval is terminal within the interval on which
an attracting return exists. No choice of periodic orbit continuation
through a neutral contact is needed. -/
theorem terminal (hf:Guide f 0) (hg:Guide g 0) (ha:vel f pole=0) (hb:vel g pole=0)
    (hw:Wheel.Turns g f) (hi:Pair f 0) (hj:Down g 0):Pair g 0:=by
  obtain ⟨a,b,c,w⟩:=hi
  obtain ⟨l,r,s⟩:=hj
  obtain ⟨x,hx,hx',hx''⟩:=s.last hg.room.zero
  obtain ⟨y,hy,hy'⟩:=w.next hf.room.zero
  obtain ⟨hk,hu⟩:=forward hg (hf.axis ha) hb hw hx'
  have hxy:=w.earlier hf hy hy' hk hu
  obtain ⟨hk,hu⟩:=backward hf (hg.axis hb) ha hw hy'
  let v:=ret (back g) y
  obtain ⟨hv,hv'⟩:=return_order (hg.axis hb) hg.hs.2.1 hu hx' hxy
  have hh:0<gap g 0 v:=by
    have he:=back_hit (hu y ⟨hy'.1.pos,le_rfl⟩)
    rw [twice] at he
    change 0<ret g v-v
    rw [he]
    exact sub_pos.mpr (sub_neg.mp hk)
  obtain ⟨d,hd,hd'⟩:=exists_between (lt_min hx.2 hv)
  have hd₁:=hd'.trans_le (min_le_left ..)
  have hd₂:=hd'.trans_le (min_le_right ..)
  exact ⟨l,d,v,⟨hx.1.trans hd,s.ray.mono le_rfl hd₁.le,s.l,hx'' _ ⟨hd,hd₁.le⟩⟩,hd₂,hv'.mono hd.le le_rfl,hh⟩
theorem Down.near (h:Down f m) (he:vel f m=0):∀ᶠg in 𝓝 f,Down g m:=by
  obtain ⟨a,b,h⟩:=h
  exact ((continuousAt_id.prodMk continuousAt_const).eventually (h.near he)).mono fun _ hh=>⟨a,b,hh⟩
theorem Pair.near (h:Pair f m) (he:vel f m=0):∀ᶠg in 𝓝 f,Pair g m:=by
  obtain ⟨a,b,c,h⟩:=h
  exact ((continuousAt_id.prodMk continuousAt_const).eventually (h.near he)).mono fun _ hh=>⟨a,b,c,hh⟩
theorem Down.hit (h:Down f m) (he:vel f m=0):∃x∈hits (field f) m,deriv (gap f m) x≤0:=by
  obtain ⟨a,b,w⟩:=h
  have hh:∀t∈Icc a b,AnalyticAt ℝ (gap f m) t:=fun t ht=>
    ((w.ray t ht).regular ((field_eval ..).trans he)).1.sub analyticAt_id
  obtain ⟨x,hx,ht,hr⟩:=find_cross false w.ab hh ⟨w.l.le,w.u.le⟩
  exact ⟨_,⟨w.ray x hx,ht⟩,hr⟩

end Chambers.Hinge

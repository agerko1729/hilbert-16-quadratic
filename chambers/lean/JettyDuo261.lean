import CornersScope261
import JettyLower261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
structure Pair (p:Params) (m:Plane) where
  l:ℝ
  c:ℝ
  lc:l<c
  low:Cross p m l
  mid:Cross p m c
  sink:p.field.trace m<0
  live:model p∈U
  eqn:hits p.field m={l,c}
theorem pair (h:Corners.Loaded 2 (model p) m) (ht:p.field.trace m<0):Nonempty (Pair p m):=by
  have he:=h.zero
  rw [←evalu] at he
  have hc:((field (model p)).nest m).encard=2:=congrArg Prod.snd h.full
  have hg:=Corners.positive_mark (n:=2) hc (by decide)
  rw [model_field] at hc hg
  have hh:=hit_count ((disk_marks p.field).subset_good hg) (horiz p) ht.ne
  have hd: (hits p.field m).encard=2:=(le_antisymm hh (nest_hits p m)).trans hc
  obtain ⟨x,y,hn,hu⟩:=Set.encard_eq_two.mp hd
  have hw (x:ℝ) (hx:x∈hits p.field m):Cross p m x:=⟨he,h.pos,hx.1,sub_eq_zero.mp hx.2⟩
  have a:=hw x (by rw [hu];simp)
  have b:=hw y (by rw [hu];simp)
  rcases hn.lt_or_gt with hl|hl
  · exact ⟨⟨x,y,hl,a,b,ht,h.live,hu⟩⟩
  exact ⟨⟨y,x,hl,b,a,ht,h.live,hu.trans (pair_comm ..)⟩⟩
namespace Pair
variable (w:Pair p m)
include w
theorem good:m∈p.field.good:=enclosed_good w.low.surrounds w.low.zero
theorem count:(p.field.nest m).encard=2:=by
  rw [le_antisymm (nest_hits ..) (hit_count w.good (horiz p) w.sink.ne),w.eqn,encard_pair w.lc.ne]
theorem all (h:x∈hits p.field m):x=w.l ∨ x=w.c:=by rw [w.eqn] at h;exact h
theorem slopes:0<deriv (δ p m) w.l ∧ deriv (δ p m) w.c<0:=by
  obtain ⟨L,R,hL,hl,hr,hleft,_,hret⟩:=sink_window w.mid w.sink w.low.ray.pos w.lc.le
  have hf (x:ℝ) (hx:x∈Icc L w.c):=hret x ⟨hL.trans_le hx.1,hx.2.trans hr.le⟩
  have ha (x:ℝ) (hx:x∈Icc L w.c):AnalyticAt ℝ (δ p m) x:=((hf _ hx).regular w.low.zero).1.sub analyticAt_id
  have hl' : δ p m w.l=0:=sub_eq_zero.mpr w.low.fix
  obtain ⟨x,hx,hv,hd⟩:=find_cross true (f:=δ p m) hl (fun x hx=>ha x ⟨hx.1,hx.2.trans w.lc.le⟩) ⟨hleft.le,hl'.ge⟩
  have he:x=w.l:=(w.all ⟨hf _ ⟨hx.1,hx.2.trans w.lc.le⟩,hv⟩).resolve_right (hx.2.trans_lt w.lc).ne
  subst x
  have ht:=lt_of_le_of_ne hd (Basin.simple w.live w.low).symm
  obtain ⟨x,hx,hv,hd⟩:=find_cross false (f:=δ p m) w.lc (fun x hx=>ha x ⟨hl.le.trans hx.1,hx.2⟩)
    ⟨hl'.ge,(sub_eq_zero.mpr w.mid.fix).le⟩
  have he:x=w.c:=(w.all ⟨hf _ ⟨hl.le.trans hx.1,hx.2⟩,hv⟩).resolve_left (fun he=>ht.not_ge (he ▸ hd))
  exact ⟨ht,lt_of_le_of_ne (he ▸ hd) (Basin.simple w.live w.mid)⟩
end Pair
end Chambers.Jetty
import SpringFlux261
import SpringInner261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
theorem Dock.impossible (h:Dock f p M N m):False:=by
  obtain ⟨w,hw⟩:=h.fleet
  rcases w.fork h.room h.family (h.guarded w hw) with ht|⟨x,G,_,hr⟩
  · exact h.small w ht.1
  obtain ⟨r,hs⟩:=Slope.ray h.family.leading.1 h.family.leading.2.1
  exact Slope.dry h hs hr
theorem visits (h:Family p M N) (hd:Double p m):Fire p.make:=by
  obtain ⟨g,hj,⟨u,M,N,r,n,hf,hr,hs,hd,hk⟩|⟨_,_,_,_,h⟩⟩:=reaches h hd
  · exact ⟨u,M,N,r,n,hf,hr,hs,hd,hj.trans hk⟩
  exact h.impossible.elim
def Finish:Prop:=∀p M N r m,Family p M N→Slope.Ray p r→Slope.Strict p r→Double p m→Access p.make
theorem run (hf:Finish) (h:Family p M N) (hd:Double p m):Access p.make:=by
  obtain ⟨u,_,_,_,_,hh,hr,hs,ht,hj⟩:=visits h hd
  exact (hf _ _ _ _ _ hh hr hs ht).prepend hj
set_option maxHeartbeats 1000000 in
theorem upper (hf:Finish):Last.tally 2 1 3≤3:=by
  apply Reef.remaining
  · intro b m hb hm ht
    exact run (p:=Rock.neg b) (m:=m) hf (M:=b.A) (N:= -1) (.inl ⟨b,hb,rfl,rfl,rfl⟩) ⟨hm,ht.trans_eq (field_trace (Rock.neg b).make m)⟩
  intro b m hb hm
  have H (M N:ℝ) (h:sides b M N) (hu:m.2∈Ioo 1 b.K):Reef.Rest (Corners.clockwise (model b) m):=by
    have he:b.field.eval m=0:=(field_eval (model b) m).trans hm.zero
    have ht:0<b.field.trace m:=by
      rw [weight hb.hp he hm.pos.ne']
      exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hu.1) (sub_neg.mpr hu.2))) hm.pos
    have hv:0<tr (model b) m:=ht.trans_eq (field_trace (model b) m)
    rw [Corners.clockwise,if_pos hv]
    exact run (p:=Rock.pos b) (m:=m) hf (M:=M) (N:=N) (.inr ⟨b,hb,h,rfl⟩) ⟨hm,hv⟩
  rcases sit hb hm with h|h|h
  · exact Surge.sink_access hb hm h
  · exact H 1 b.K (.inl ⟨rfl,rfl,h.2.2.1⟩) h.1
  exact H b.K 1 (.inr ⟨rfl,rfl,h.2.1⟩) h.1
end Chambers.Rock.Spring
import SpringFamily261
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
def Open (p:Raw) (m:Plane):=0<m.2 ∧ 0<tr p.make m ∧ m∈(field p.make).good
theorem Open.zero (ha:Open p m):vel p.make m=0:=(field_eval ..).symm.trans ha.2.2.1
theorem Open.room (ha:Open p m) (h:Family p M N):Corners.Room p.make m:=
  ⟨h.degree,ha.zero,(good_det ha.2.2).trans_eq (field_det ..)⟩
theorem negative {b:Params} (hb:LeastSide b) (ha:Open (Rock.neg b) m) (hx:x∈hits b.field m):b.α<0:=by
  have ht:0<b.field.trace m:=(field_trace (Rock.neg b).make m).symm ▸ ha.2.1
  have hm:m∈b.field.marks:=by
    apply encard_ne_zero.mp
    exact ne_of_gt ((encard_pos.mpr ⟨_,hx⟩).trans_le (hit_count ha.2.2 (horiz b) ht.ne'))
  rcases Params.sign_of_upper_mark hb.hp ha.1 hm with h|h|h
  · exact (ht.not_ge h.1.le).elim
  · exact (ht.ne' h.1).elim
  exact h.2
namespace Family
variable (h:Family p M N) (ha:Open p m)
include h ha
theorem curves (hx:x∈hits (field p.make) m) (hn:deriv (Confinement.delta (field p.make) m) x=0):
    0 < iteratedDeriv 2 (Confinement.delta (field p.make) m) x:=by
  have he:=ha.2.2.1
  have hh:(field p.make).FirstHit (markRay m) (launch m x) (launch m x):=by
    simpa only [sub_eq_zero.mp hx.2] using hx.1.hit
  rw [delta_eq hx.1 he,sub_eq_zero] at hn
  rw [delta_second hx.1 he]
  have hs:=h
  rcases hs with ⟨b,hb,rfl,rfl,rfl⟩|⟨b,hb,hk,rfl⟩
  · exact ChamberNegative.neutral_nonsink hb.pos hb.left hb.right hb.theta (negative hb ha hx).le he ha.1 hx.1.pos hh hn
  have ht:=h.middle hb rfl ha.zero ha.1 ha.2.1
  exact ((ChamberNegative.both_neutral hb he ha.1 hx.1.pos hh hn).resolve_left (fun e=>ht.2.not_ge e.1.le)).2
theorem loads (hd:Surge.Fold.Divided ((p.make,m),x)):Corners.Loaded 2 p.make m:=by
  obtain ⟨l,r,hl,hr⟩:=hd
  have ht:0<(field p.make).trace m:=(field_trace p.make m).symm ▸ ha.2.1
  rcases h with ⟨b,hb,rfl,rfl,rfl⟩|⟨b,hb,hk,rfl⟩
  · exact source_pair hb ha.1 ht ha.2.2 hl hr le_rfl
  exact double_pair hb ha.1 ht.ne' ha.2.2 hl hr le_rfl
theorem sign (hx:x∈hits (field p.make) m) (hn:deriv (Confinement.delta (field p.make) m) x=0) (u:Plane):
    0<fderiv ℝ passage ((p.make,m),x) ((spike p N,u),0):=
  thrust h.law (h.safe (ha.room h) ha.1 ha.2.1) ha.2.2.1 ha.2.1.ne' hx hn u
end Family
end Chambers.Rock.Spring
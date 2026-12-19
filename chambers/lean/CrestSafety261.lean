import CrestOnly261
import CrestAvoid261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
variable {u:ℝ}

theorem safe (h:Area p) (hc:0<p.C) (hm:m∈p.field.good) (hy:0<m.2) (hj:0<J)
    (ht:p.field.trace m≤0) (hg:p.q<0→0≤Trident.G p) (hs:Tip p s):Transfer.safe p m s J:=by
  have ha:m.2≤p.A:=le_of_not_gt fun hn=>ht.not_gt ((up_trace h hm.1 hy).mpr hn)
  have hu:=ha.trans_lt hs.1
  have hd:=FourCycles.good_det hm
  intro x hx hz
  have hw:0<(x+m).2:=((clearTrack h.range (hy.trans hu) hu).2 _ hx).1
  have hn:=track_ne hm hj hx
  apply hs.only h hc hz
  rcases h.ne.lt_or_gt with hq|hq
  · rcases (hg hq).eq_or_lt with he|he
    · have hv:Trident.Sound p m:=⟨h,hq,hm.1,hd,hy⟩
      exact (track_free h (h.negative_simple hq hm.1 hy hd) (hv.edgeCase he.symm ht) hm hy hj hx hz).elim
    have hQ:Trident.qualifies p m (euclid x) (x+m):=⟨hw.le,track_high h hq hx,by simp⟩
    exact (up_trace h hz hw).mp (Trident.slow h hq he hm.1 hy hd (ChamberFlightRadius.euclid_pos hn) hQ hz)
  by_contra! he
  have hi:=FourCycles.Confinement.slope_neg p (h.bounds hq) hw (.inl he)
  have hh:0<p.field.det (x+m):=by
    rw [(Ascend.Basin.axis_zero h hz).2.2.2.1]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hw) hi
  exact hn (by simpa using h.same hz hm.1 hw hy hh.le hd.le)
end Chambers.Crest
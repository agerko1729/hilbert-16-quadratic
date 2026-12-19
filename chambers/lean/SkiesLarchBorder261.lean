import SkiesLarchMark261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Trine
variable {w:Data}
def Proper (v:Deck) (p:Params):=v.fit p∧Quay p∧0<v.L p∧v.Ahead p
theorem Proper.install (h:Proper v p):∃w,v.Placed p w:=v.place h.1 h.2.1 h.2.2.1 h.2.2.2
theorem proper (h:v.Placed p w):Proper v p:=⟨h.go,h.quay,h.high,h.prior⟩
theorem between (r:Coast.Row p) (h:p.C<0) (hy:y∈Ioo (0:ℝ) 1) (hh:well p y<0):
    -y∈Ioo r.b r.c:=by
  have hz: -y<0:=neg_neg_of_pos hy.1
  rw [well_val p hy.1,←neg_sq y,←Fence.Two.value hz.ne,r.quad] at hh
  have he:0<p.C*(-y-r.a)*(-y-r.d):=mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h (by linarith only [hy.2,r.low]))
    (sub_neg.mpr (hz.trans r.top))
  have hi:(-y-r.b)*(-y-r.c)<0:=neg_of_mul_neg_right (by linarith only [hh]) he.le
  rcases mul_neg_iff.mp hi with he|he
  · exact ⟨sub_pos.mp he.1,sub_neg.mp he.2⟩
  exact ((sub_neg.mp he.1).not_gt (r.bc.trans (sub_pos.mp he.2))).elim
theorem ahead (h:Quay p) (hy:y∈Ioo (0:ℝ) 1) (hh:well p y<0) (hx:v.X p (-y)≤v.X p p.A):v.Ahead p:=by
  intro r _
  exact (v.dec_X h (between r h.C hy hh).2 r.right).trans_le hx
theorem border (h:Proper v p) (hy:y∈Ioo (0:ℝ) 1) (hh:well p y<0):v.X p (-y)<v.X p p.A:=by
  obtain ⟨w,hw⟩:=h.install
  obtain ⟨r,hr,_⟩:=hw.quay.supply
  have he:=v.dec_X hw.quay (between r hw.quay.C hy hh).1 (neg_neg_of_pos hy.1)
  apply he.trans
  unfold Deck.X;rw [←hw.edge,←(hw.order r hr).2.2]
  exact neg_lt_neg hw.h.hB
theorem inferred (hf:v.fit p) (hq:Quay p) (hl:0<v.L p) (h:w.Roots) (he:w.f=v.rf p) (hy:w.q=v.edge p p.A):v.Placed p w:=by
  refine ⟨hf,hq,hl,?_,h,he,hy⟩
  intro r hr
  have ha:=v.marks hf hq.A hl (r.low.trans neg_one_lt_zero).ne r.ra (signs r hq.C).1
  have hc:=v.marks hf hq.A hl r.right.ne r.rc (signs r hq.C).2.1
  rw [←he] at ha hc
  have hh:=v.dec_X hq (r.ab.trans r.bc) r.right
  have hn:(v.edge p r.c)≠w.q:=by rw [hy];exact fun e=>(r.right.trans hq.A).ne (v.rigid hl e)
  unfold Deck.X at hh ⊢
  rw [←hy]
  rcases h.marks hc.1 hc.2.le with hc|hc|hc
  · rw [hc];exact neg_lt_neg (h.hB.trans h.hA)
  · exact (hn hc).elim
  rw [hc] at hh
  rcases h.marks ha.1 ha.2.le with ha|ha|ha
  · rw [ha] at hh;exact (hh.not_ge ((neg_neg_of_pos h.posA).trans h.v).le).elim
  · rw [ha] at hh;exact (hh.not_ge ((neg_neg_of_pos h.hC).trans h.v).le).elim
  rw [ha] at hh;exact hh.false.elim
theorem arrived {r:Pole w} (h:r.Shore) (hs:r.σ=1) (ht:Weak w) (hb:0<h.par.β):h.deck.Placed h.par w:=
  inferred (h.initial_fit hs) (h.supports ht hb) (h.initial_pos hs) h.h (h.initial_field hs).symm (h.initial_edge hs ht)
end Chambers.Skies.Median.Haven.Larch
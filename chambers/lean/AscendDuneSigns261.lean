import AscendDunePoles261
import AscendDuneDelta261
import AscendDuneConvex261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


open Binest (Circle)
variable {u : Site} {z : Plane} {K : Set Plane}
theorem Ready.wake (h : Ready n u m) (hn : n≠0) : ∃ K,Circle u.emit m K := by
  have hs := h.low.1.size
  have he : occupied u.emit m := occupied_iff.mpr (by rw [hs];change (n:ℕ∞)≠0;exact_mod_cast hn)
  obtain ⟨K,hK⟩ := he
  exact ⟨K,hK.1.1,hK.2.2,h.low.1.zero⟩

theorem Canvas.below (h : Canvas u) (hv : Pure u.emit) (ha : 0≤u.a) (hb : u.b<0)
    (hm : east m) (ho : Circle u.emit m K) (ht : tr u.emit m<0) : False :=
  h.bend hm ho (hv m ho.zero) ha hb.le ht ((h.low hb hv hm ho).1 ht)
theorem Ready.side (h : Ready n u m) (hs : Span u m z) (hn : n≠0) (ha : u.a≠0) : 0<u.a := by
  rcases ha.lt_or_gt with ha|ha
  swap;exact ha
  have hb := hs.positive.resolve_left ha.not_gt
  obtain ⟨K,hK⟩ := h.wake hn
  have hg := hK.rev.push u.dualize
  rw [Site.turn_eq] at hg
  exact (hs.dual.toCanvas.below hs.dual.pure hb.le ha ⟨hs.dual.first,hs.dual.second⟩ hg
    (by rw [dual_trace];exact neg_neg_of_pos h.low.1.warm)).elim

theorem Ready.single (h : Ready n u m) (hb : u.b<0) : n≤1 := by
  by_cases hn : n=0
  · omega
  obtain ⟨K,hK⟩ := h.wake hn
  have hx := ((h.toCanvas.low hb h.pure h.active hK).2 h.low.1.warm).2
  have he : (sizes u.emit m).2≤1 := encard_le_one_iff_subsingleton.mpr hx
  rw [h.low.1.size] at he
  change (n:ℕ∞)≤1 at he
  exact_mod_cast he

def P (u : Site) := 1+(u.N-1)/(u.M*u.N-1)
def Q (u : Site) := 1+(u.M-1)/(u.M*u.N-1)
def offsetD (u : Site) := (1-P u)*u.e+(1-Q u)*u.l

theorem Canvas.prod (h : Canvas u) : 0<u.M*u.N-1 :=
  sub_pos.mpr (h.hor.trans (lt_mul_of_one_lt_right h.pos h.ver))
theorem Canvas.P (h : Canvas u) : 0<Dune.P u :=
  add_pos zero_lt_one (div_pos (sub_pos.mpr h.ver) h.prod)
theorem Canvas.Q (h : Canvas u) : 0<Dune.Q u :=
  add_pos zero_lt_one (div_pos (sub_pos.mpr h.hor) h.prod)
theorem Canvas.neutral (h : Canvas u) (z : Plane) :
    div u (Dune.P u) (Dune.Q u) z = offsetD u-Dune.P u*(u.a/z.1)-Dune.Q u*(u.b/z.2) := by
  unfold div offsetD
  rw [tr_emit]
  have ht := h.prod.ne'
  unfold Dune.P Dune.Q
  linear_combination -(z.1+z.2) * (mul_inv_cancel₀ ht)
theorem Canvas.increase (h : Canvas u) (hm : east m) (hz : vel u.emit m=0)
    (ha : 0<u.a) (hb : u.b≤0) : tr u.emit m<offsetD u := by
  rw [←at_zero (P:=Dune.P u) (Q:=Dune.Q u) hz hm.1.ne' hm.2.ne,h.neutral m]
  linarith only [mul_pos h.P (div_pos ha hm.1),mul_nonneg h.Q.le (div_nonneg_of_nonpos hb hm.2.le)]
theorem Canvas.decrease (h : Canvas u) (hx : z.1<0) (hy : 0<z.2) (hz : vel u.emit z=0)
    (ha : 0<u.a) (hb : u.b≤0) : offsetD u<tr u.emit z := by
  rw [←at_zero (P:=Dune.P u) (Q:=Dune.Q u) hz hx.ne hy.ne',h.neutral z]
  linarith only [mul_neg_of_pos_of_neg h.P (div_neg_of_pos_of_neg ha hx),
    mul_nonpos_of_nonneg_of_nonpos h.Q.le (div_nonpos_of_nonpos_of_nonneg hb hy.le)]
theorem Span.trapped (h : Span u m z) (ha : 0<u.a) (hb : u.b≤0) : tr u.emit m<tr u.emit z :=
  (h.toCanvas.increase ⟨h.first,h.second⟩ h.zero ha hb).trans (h.toCanvas.decrease h.west h.north h.other ha hb)

end Chambers.Ascend.Dune

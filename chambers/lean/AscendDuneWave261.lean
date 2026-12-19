import AscendDunePair261
import DuplexWeight261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


open Function Binest Wheel
open Binest (Circle)
variable {u : Site} {z : Plane} {K : Set Plane}
def east (z : Plane) := 0<z.1 ∧ z.2<0

theorem Canvas.first (h : Canvas u) (hm : 0<m.1) (hc : Circle u.emit m K)
    (hz : z∈K) : 0<z.1 := by
  have hv := hc.push h.push
  have he : u.point z∈place u.frame (u.e,0) '' K := ⟨z,hz,rfl⟩
  have hG := hv.orbit
  rw [Tests.spec] at hG
  obtain ⟨L,hL,hne,⟨T,hT,hp⟩,heq⟩ := hG
  let v : FourCycles.Loop (Tests.chart u.raw).field := ⟨L,hL,hne,T,hT,hp⟩
  obtain ⟨s,hs⟩ := (show u.point z∈range L by rwa [heq])
  rcases FourCycles.Perko.Chart.half_plane v with ha|ha
  · have he : 0<(L s).2 := ha s
    rwa [hs,Site.image] at he
  obtain ⟨t,ht⟩ := (FourCycles.Perko.Chart.frame.surrounds_level
    (show FourCycles.Surrounds (range v.z) (u.point m) by rw [show range v.z=_ from heq];exact hv.around)).2
  simp only [FourCycles.Perko.Chart.height] at ht
  change (u.point m).2<(L t).2 at ht
  rw [Site.image] at ht
  exact ((ha t).not_gt (hm.trans ht)).elim

theorem Canvas.quarter (h : Canvas u) (hm : east m) (hc : Circle u.emit m K) (hz : z∈K) : east z := by
  have hs := hc.rev.push u.dualize
  rw [Site.turn_eq] at hs
  exact ⟨h.first hm.1 hc hz,neg_pos.mp (h.dual.first (m:=Site.turn m) (z:=Site.turn z) (neg_pos.mpr hm.2)
    hs ⟨z,hz,Site.turn_eq z⟩)⟩
theorem segment_east (ha : east m) (hb : east z) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    east (Flux.ray m (z-m) t) := by
  have hh := Binest.Simul.above ha.1 hb.1 ht
  have hv := Binest.Simul.above (neg_pos.mpr ha.2) (neg_pos.mpr hb.2) ht
  unfold Binest.Simul.mix at hh hv
  unfold east Flux.ray
  change 0<m.1+t*(z.1-m.1) ∧ m.2+t*(z.2-m.2)<0
  constructor <;> linarith only [hh,hv]

theorem Canvas.forbidden (h : Canvas u) (hm : east m) (hc : Circle u.emit m K)
    {G : Plane→Plane} (hs : ∀ z,east z → ContDiffAt ℝ 1 G z)
    (hd : ∀ z,east z → 0<Flux.div G z) (ha : ∀ z∈K,wedge (vel u.emit z) (G z)=0) : False := by
  obtain ⟨z,hz,_,⟨T,hT,ht⟩,rfl⟩ := hc.orbit
  let A := (jac u.emit m).1.2
  let H := fun t=>A*Flux.flux G m (z t-m)
  have hp : Periodic H T := by intro t;unfold H;rw [ht]
  have hu (t : ℝ) : 0<deriv H t := by
    have hb := h.quarter hm hc (mem_range_self t)
    have hh : Flux.smooth G m (z t-m) := fun _ hv=>hs _ (segment_east hm hb hv)
    have hpos : 0<Flux.mean G m (z t-m) := by
      apply intervalIntegral.integral_pos zero_lt_one hh.div
      · intro s hs
        exact mul_nonneg hs.1.le (hd _ (segment_east hm hb ⟨hs.1.le,hs.2⟩)).le
      refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
      simpa only [one_mul] using hd _ (segment_east hm hb ⟨zero_le_one,le_rfl⟩)
    have hv := hz t
    rw [field_eval] at hv
    have hw := (Flux.rate hv hh (ha _ (mem_range_self t))).const_mul A
    change HasDerivAt H _ t at hw
    rw [hw.deriv,←mul_assoc]
    exact mul_pos (hc.turn (mem_range_self t)) hpos
  exact (strictMono_of_deriv_pos hu (show 0<0+T by simpa using hT)).ne (hp 0).symm
end Chambers.Ascend.Dune

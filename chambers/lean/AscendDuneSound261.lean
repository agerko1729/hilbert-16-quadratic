import AscendDuneSigns261
import AscendDuneBearing261
import RawLineClean261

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

theorem Canvas.infinity (h : Canvas u) : ¬badInfinity u.emit := by
  rintro ⟨⟨x,y⟩,hn,he,hc⟩
  have hm : u.M≠1 := h.hor.ne'
  have hv : u.N≠1 := h.ver.ne'
  by_cases hx : x=0
  · have hy : y≠0 := fun hy=>hn (by simp [hx,hy])
    rcases hc with hc|hc
    · simpa [hom,Site.emit,hx,hy] using congrArg Prod.snd hc
    simp [Chambers.turn,Site.emit,hx,hy,sub_ne_zero.mpr hm.symm] at hc
  by_cases hy : y=0
  · rcases hc with hc|hc
    · simpa [hom,Site.emit,hy,hx] using congrArg Prod.fst hc
    simp [Chambers.turn,Site.emit,hx,hy,sub_ne_zero.mpr hv] at hc
  have hu : (u.N-1)*x=(u.M-1)*y := by
    apply mul_left_cancel₀ (mul_ne_zero hx hy)
    simp [ang,hom,Site.emit] at he
    linarith only [he]
  rcases hc with hc|hc
  · have hg : x+u.M*y=0 := by
      apply mul_left_cancel₀ hx
      have he := congrArg Prod.fst hc
      simp [hom,Site.emit] at he
      linarith only [he]
    have hh : (u.M*u.N-1)*y=0 := by linear_combination (u.N-1)*hg-hu
    exact mul_ne_zero h.prod.ne' hy hh
  rw [axes_turn h x y hu] at hc
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (show x^2+y^2≠0 by positivity))
    (sub_ne_zero.mpr hv)) hx hc

theorem Canvas.flat (h : Canvas u) (hb : u.b=0) (he : vel u.emit m=0) (ht : tr u.emit m≠0) :
    Tests.Clean (field u.emit) m := by
  have hw := h.bank
  apply Tests.Clean.unpush hw
  exact Tests.line_clean (show u.bank.g=0 from neg_eq_zero.mpr hb) h.flipped.left.ne' h.flipped.right.ne
    (neg_ne_zero.mpr h.flipped.tilt.ne') h.flipped.small.ne
    (by rw [hw.forward,he,act_zero]) (by rw [(hw.eigenvalues m).1];exact ht)

theorem Canvas.far (h : Canvas u) (hp : Pure u.emit) (ha : 0<u.a) (hb : u.b<0)
    (he : east m.swap) (ht : 0<tr u.emit m) (ho : Circle u.emit m K) : False := by
  have hv := u.switch_vel
  have hj : act Site.switch m+0=m.swap := by ext <;> simp [act,Site.switch]
  have hs := ho.push hv
  have hh := (hv.eigenvalues m).1
  rw [hj] at hs hh
  have hk := hs.rev.push u.flip.dualize
  rw [Site.turn_eq] at hk
  have hf := h.flipped.dual
  exact hf.below (pure_dual (Pure.pull hv.inverse hp)) ha.le hb ⟨neg_pos.mpr he.2,neg_neg_of_pos he.1⟩ hk
    (by rw [dual_trace,hh];exact neg_neg_of_pos ht)

structure Sound (u : Site) : Prop extends Canvas u where
  pure : Pure u.emit
  first : 0<u.a
  last : u.b≤0
  marks : ∀z,vel u.emit z=0 → 0<tr u.emit z ∧ (east z ∨ east z.swap)

theorem Sound.finite (h : Sound u) : ¬badFinite u.emit := by
  rintro ⟨a,ha,hp|hp⟩
  · exact (h.pure a ha).ne' hp
  exact (h.marks a ha).1.ne' hp.2

theorem Sound.neutral (h : Sound u) : ¬neutral u.emit := by
  intro hn
  obtain ⟨G,P,r,hP,hd⟩ := (Return.neutral_iff_return _).mp hn
  obtain ⟨m,⟨hm,_⟩,ha,_⟩ := FourCycles.periodic_orbit_mark hP.1
  rw [field_eval] at hm
  have he : Circle u.emit m G := ⟨hP.1,ha,hm⟩
  obtain ⟨ht,hx⟩ := h.marks _ hm
  rcases h.last.eq_or_lt with hb|hb
  · exact h.toCanvas.flat hb hm ht.ne' G ha P r hP hd
  rcases hx with hx|hx
  · exact ((h.toCanvas.low hb h.pure hx he).2 ht).1 G ha P r hP hd
  exact h.toCanvas.far h.pure h.first hb hx ht he
end Chambers.Ascend.Dune

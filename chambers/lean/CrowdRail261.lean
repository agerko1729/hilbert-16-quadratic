import CrowdPeg261
/-! SecLane261 with a marked nest, without restrictions on other
foci. Strictly nested comparisons in reverse crossing order
supply an interval of regular fields with two cycles. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.CrowdPair
open Chambers.Affine Wheel
open Fence.Crowd (Doubled Full)
theorem no_larger {f g k n : Coeff} {K H S : Set Plane} {p : Plane}
    (b : Bands f g k K H) (h : Doubled f)
    (hn : Guard n S) (he : Enters f n S) (hp : RadialPull f S)
    (hin : p∈inner S) (hout : p∉inner K) (hs : 0<spin f p) : False := by
  obtain ⟨G,hg,_,hi,_⟩ := hn.forward_shell h.rotor b.big he hp b.out.exits h.finite hin hout hs
  exact h.no_exterior b hg hi

structure Route where
  F : ℝ → Coeff
  top : ℝ
  cont : Continuous F
  simple : ∀ t∈Ioo 0 top, SimpleZeros (F t)
  full : ∀ t∈Ioo 0 top, Full (F t)
  center : ∀ t∈Ioo 0 top, 0<det (F t) 0
  focus : ∀ t∈Ioo 0 top, tr (F t) 0^2<4*det (F t) 0
  index : ∀ t∈Ioo 0 top, det (F t) (peg 1)<0
  solo : ∀ t∈Ioo 0 top,∀z,vel (F t) z=0 → det (F t) z<0 → z=peg 1
  saddle : ∀ t∈Ioo 0 top, vel (F t) (peg 1)=0
  rotor : ∀ t∈Ioo 0 top, Rotor (F t)
  trace : ∀ t∈Ioo 0 top, 0<tr (F t) 0
  good : ∀ t∈Ioo 0 top, ¬badInfinity (F t)
  lead : ∀ t∈Ioo 0 top, leadingTag (F t)=2
  one : ∀ t∈Ioo 0 top, angularTag (F t)=1
  turn : ∀ t∈Ioo 0 top, ∀ s∈Ioo 0 top, t<s → Turns (F s) (F t)

namespace Route
variable (L : Route) {t s u v r x y : ℝ} {K H : Set Plane}
abbrev interval := Ioo 0 L.top

structure Crossing (t x : ℝ) (K : Set Plane) : Prop where
  ht : t∈L.interval
  positive : 0<x
  periodic : (field (L.F t)).PeriodicOrbit K
  marked : FourCycles.Surrounds K 0
  rim : peg x∈Wheel.rim K

def Ok (t : ℝ) := ∃ u x K v y H, L.Crossing u x K ∧ L.Crossing v y H ∧ u<t ∧ t<v ∧ y<x

theorem speed (ht : t∈L.interval) (hr : r∈Ioo (0:ℝ) 1) : 0<spin (L.F t) (peg r) := by
  have hs : spin (L.F t) (peg 1)=0 := by simp [spin,L.saddle _ ht,wedge]
  have hi := (L.rotor _ ht).inner (show peg 1≠0 by simp [peg]) hs.ge hr
  simpa only [peg_scale,mul_one] using hi

theorem guard (ht : t∈L.interval) (h : (field (L.F t)).PeriodicOrbit K) (hm : FourCycles.Surrounds K 0) : Guard (L.F t) K :=
  periodic_guard (L.rotor _ ht) (L.center _ ht) h hm

theorem crossing (ht : t∈L.interval) (h : (field (L.F t)).PeriodicOrbit K) (hm : FourCycles.Surrounds K 0) : ∃ x, L.Crossing t x K := by
  obtain ⟨x,hx,hh⟩ := (L.guard ht h hm).peg
  exact ⟨x,ht,hx,h,hm,hh⟩

variable {L}
theorem Crossing.guard (h : L.Crossing t x K) : Guard (L.F t) K := L.guard h.ht h.periodic h.marked
theorem Crossing.regular (h : L.Crossing t x K) : RegularRim (L.F t) K := RegularRim.of_orbit h.periodic

theorem Crossing.below (h : L.Crossing t x K) : x<1 := by
  by_contra! hn
  have hz := L.saddle _ h.ht
  rcases hn.eq_or_lt with he|he
  · rw [he] at hz;exact h.regular _ h.rim hz
  exact spin_move (h.guard.positive (peg_lt h.rim one_pos he) (by simp [peg])) hz

theorem Crossing.separate (h : L.Crossing u x K) (k : L.Crossing v y H) (ht : u<v) : x≠y := by
  have he := (L.turn _ h.ht _ k.ht ht).enters k.regular
  have hd := k.guard.avoids_rim (L.rotor _ h.ht) he h.periodic
  intro hh;exact Set.disjoint_left.mp hd h.rim.1 (hh.symm ▸ k.rim)

theorem Crossing.bands (h : L.Crossing u x K) (k : L.Crossing v y H)
    (hu : u<t) (hv : t<v) (hy : y<x) : Bands (L.F t) (L.F u) (L.F v) K H := by
  have ht : t∈L.interval := ⟨h.ht.1.trans hu,hv.trans k.ht.2⟩
  have he := L.turn _ h.ht _ ht hu
  have hi := L.turn _ ht _ k.ht hv
  exact ⟨h.guard,k.guard,he.beyond h.regular,he.out_push h.guard h.regular,
    hi.enters k.regular,hi.pull k.guard k.regular,_,k.rim.1,peg_lt h.rim k.positive hy,
      L.speed ht ⟨k.positive,k.below⟩⟩

theorem Ok.valid (h : L.Ok t) : t∈L.interval := by
  obtain ⟨_,_,_,_,_,_,a,b,u,v,_⟩ := h
  exact ⟨a.ht.1.trans u,v.trans b.ht.2⟩

theorem Ok.double (h : L.Ok t) : Doubled (L.F t) := by
  have ht := h.valid
  obtain ⟨_,_,_,_,_,_,a,b,u,v,q⟩ := h
  exact ⟨L.simple _ ht,L.center _ ht,L.rotor _ ht,L.trace _ ht,L.good _ ht,L.one _ ht,L.lead _ ht,L.full _ ht,⟨_,L.saddle _ ht,L.index _ ht⟩,_,_,_,_,a.bands b u v q⟩

theorem Ok.terminal (h : L.Ok t) (k : L.Crossing u x K) (hts : t≤s) (hsu : s<u) : L.Ok s := by
  have hd := h.double
  have ht := h.valid
  obtain ⟨v,y,H,w,z,G,a,b,hv,hw,hz⟩ := h
  have htu := hts.trans_lt hsu
  have he := L.turn _ ht _ k.ht htu
  have hxy : x<y := by
    rcases lt_or_gt_of_ne (a.separate k (hv.trans htu)) with h₁|h₁
    · exact (no_larger (a.bands b hv hw hz) hd k.guard (he.enters k.regular)
        (he.pull k.guard k.regular) (peg_lt k.rim a.positive h₁) (fun h => inner_ne h a.rim.1)
        (L.speed ht ⟨a.positive,a.below⟩)).elim
    exact h₁
  exact ⟨v,y,H,u,x,K,a,k,hv.trans_le hts,hsu,hxy⟩

theorem Ok.between (h : L.Ok t) (k : L.Ok u) (hs : s∈Icc t u) : L.Ok s := by
  obtain ⟨_,_,_,_,_,_,_,b,_,hv,_⟩ := k
  exact h.terminal b hs.1 (hs.2.trans_lt hv)

def Works (L : Route) := ∃t,L.Ok t
end Route
end Chambers.CrowdPair


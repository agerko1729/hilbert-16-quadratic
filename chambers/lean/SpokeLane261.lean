import SpokeStrict261
import SecDoubleGerm261
import SecLarger261

/-! Ordered crossings at a secant. Sheared witness curves provide the
    strict inward and outward inequalities. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Spoke
open Chambers.Affine Wheel Node.Elliptic
variable {f g k n : Coeff} {K H S : Set Plane} {p : Plane}
theorem larger (b : Bands f g k K H) (h : Double f)
    (hn : Guard n S) (he : Enters f n S) (hp : RadialPull f S)
    (hin : p∈inner S) (hout : p∉inner K) (hs : 0<spin f p) : False := by
  have hc : Continuous (fun f => spin f p) := by unfold spin vel hom wedge;fun_prop
  have hm := h.near.and ((b.near h.rotor).and ((he.near hn).and
    ((hp.near hn h.rotor).and (hc.continuousAt.eventually_const_lt hs))))
  have hv : Tendsto (tilt f) (𝓝 (0:Plane)) (𝓝 f) := by simpa only [tilt_base] using (tilt_cont f).tendsto 0
  obtain ⟨v,hu,hh,hb,he,hp,hs⟩ := ((tilt_dense h.inf h.lead h.unique).and_eventually (hv.eventually hm)).exists
  have hz := (h.rotor.tilted v).base
  have hh := hh hz
  have hb := hb hz
  obtain ⟨G,hg,_,hi,_⟩ := hn.forward_shell hh.rotor hb.big he (hp hz) hb.out.exits hh.finite hin hout hs
  exact hh.no_exterior hb hu hg hi

structure Route where
  F : ℝ → Coeff
  top : ℝ
  cont : Continuous F
  simple : ∀ t∈Ioo 0 top, SimpleZeros (F t)
  center : ∀ t∈Ioo 0 top, 0<det (F t) 0
  rotor : ∀ t∈Ioo 0 top, Rotor (F t)
  trace : ∀ t∈Ioo 0 top, 0<tr (F t) 0
  good : ∀ t∈Ioo 0 top, ¬badInfinity (F t)
  lead : ∀ t∈Ioo 0 top, leadingTag (F t)=0
  one : ∀ t∈Ioo 0 top, angularTag (F t)=1
  up : ∀ t∈Ioo 0 top, ∀ x:ℝ,0<x → 0<spin (F t) (peg x)
  polar : ∀ t∈Ioo 0 top, ∀ K,(field (F t)).PeriodicOrbit K →
    ∀x:ℝ,0<x → peg x∈K → FourCycles.Surrounds K 0
  rail : ∀ t∈Ioo 0 top, Nonempty (Rail (F t))
  shift : ∀ t∈Ioo 0 top,∀ s∈Ioo 0 top,Rail.Shift (F t) (F s) (s-t)

namespace Route
variable (L : Route) {t s u v r x y : ℝ} {K H : Set Plane}
abbrev interval := Ioo 0 L.top

structure Crossing (t x : ℝ) (K : Set Plane) : Prop where
  ht : t∈L.interval
  positive : 0<x
  periodic : (field (L.F t)).PeriodicOrbit K
  rim : peg x∈Wheel.rim K

def Ok (t : ℝ) := ∃ u x K v y H, L.Crossing u x K ∧ L.Crossing v y H ∧ u<t ∧ t<v ∧ y<x

theorem guard (ht : t∈L.interval) (h : (field (L.F t)).PeriodicOrbit K) (hs : FourCycles.Surrounds K 0) : Guard (L.F t) K :=
  periodic_guard (L.rotor _ ht) (L.center _ ht) h hs

theorem crossing (ht : t∈L.interval) (h : (field (L.F t)).PeriodicOrbit K) (hs : FourCycles.Surrounds K 0) : ∃ x, L.Crossing t x K := by
  obtain ⟨x,hx,hh⟩ := (L.guard ht h hs).peg
  exact ⟨x,ht,hx,h,hh⟩

variable {L}
theorem Crossing.pole (h : L.Crossing t x K) : FourCycles.Surrounds K 0 :=
  L.polar _ h.ht _ h.periodic _ h.positive h.rim.1
theorem Crossing.guard (h : L.Crossing t x K) : Guard (L.F t) K := L.guard h.ht h.periodic h.pole
theorem Crossing.inside (h : L.Crossing t x K) (hs : s∈L.interval) (hu : s<t) : In (L.F s) x :=
  (strict (L.rotor _ hs) h.guard h.periodic h.pole (L.center _ h.ht) h.rim (L.rail _ h.ht).some
    (L.shift _ h.ht _ hs) (sub_neg.mpr hu).ne).2 (sub_neg.mpr hu)
theorem Crossing.outside (h : L.Crossing t x K) (hs : s∈L.interval) (hu : t<s) : Out (L.F s) x :=
  (strict (L.rotor _ hs) h.guard h.periodic h.pole (L.center _ h.ht) h.rim (L.rail _ h.ht).some
    (L.shift _ h.ht _ hs) (sub_pos.mpr hu).ne').1 (sub_pos.mpr hu)
theorem Crossing.separate (h : L.Crossing u x K) (k : L.Crossing v y H) (ht : u<v) : x≠y := by
  obtain ⟨f,G,hG,hp,he,_⟩ := k.inside h.ht ht
  have hd := hG.avoids_rim (L.rotor _ h.ht) he h.periodic
  intro hh;exact Set.disjoint_left.mp hd h.rim.1 (hh.symm ▸ hp)
theorem Crossing.bands (h : L.Crossing u x K) (k : L.Crossing v y H)
    (hu : u<t) (hv : t<v) (hy : y<x) :
    ∃ f g I J, Bands (L.F t) f g I J ∧ peg x∈Wheel.rim I := by
  have ht : t∈L.interval := ⟨h.ht.1.trans hu,hv.trans k.ht.2⟩
  obtain ⟨f,I,hi,hx,he,he'⟩ := h.outside ht hu
  obtain ⟨g,J,hj,hz,hf,hf'⟩ := k.inside ht hv
  exact ⟨_,_,_,_,⟨hi,hj,he,he',hf,hf',_,hz.1,peg_lt hx k.positive hy,L.up _ ht _ k.positive⟩,hx⟩
theorem Ok.valid (h : L.Ok t) : t∈L.interval := by
  obtain ⟨_,_,_,_,_,_,a,b,u,v,_⟩ := h
  exact ⟨a.ht.1.trans u,v.trans b.ht.2⟩

theorem Ok.double (h : L.Ok t) : Double (L.F t) := by
  have ht := h.valid
  obtain ⟨_,_,_,_,_,_,a,b,u,v,q⟩ := h
  obtain ⟨_,_,_,_,hy,_⟩ := a.bands b u v q
  exact ⟨L.simple _ ht,L.center _ ht,L.rotor _ ht,L.trace _ ht,L.good _ ht,L.one _ ht,L.lead _ ht,_,_,_,_,hy⟩

theorem Ok.terminal (h : L.Ok t) (k : L.Crossing u x K) (hts : t≤s) (hsu : s<u) : L.Ok s := by
  have hd := h.double
  have ht := h.valid
  obtain ⟨v,y,H,w,z,G,a,b,hv,hw,hz⟩ := h
  have htu := hts.trans_lt hsu
  obtain ⟨_,_,_,_,he,hR⟩ := a.bands b hv hw hz
  obtain ⟨_,_,hU,hW,hE,hF⟩ := k.inside ht htu
  have hxy : x<y := by
    rcases lt_or_gt_of_ne (a.separate k (hv.trans htu)) with h₁|h₁
    · exact (larger he hd hU hE hF (peg_lt hW a.positive h₁) (fun h => inner_ne h hR.1)
        (L.up _ ht _ a.positive)).elim
    exact h₁
  exact ⟨v,y,H,u,x,K,a,k,hv.trans_le hts,hsu,hxy⟩

theorem Ok.between (h : L.Ok t) (k : L.Ok u) (hs : s∈Icc t u) : L.Ok s := by
  obtain ⟨_,_,_,_,_,_,_,b,_,hv,_⟩ := k
  exact h.terminal b hs.1 (hs.2.trans_lt hv)

end Route
end Chambers.Spoke

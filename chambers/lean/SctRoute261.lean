import SctDouble261
import SecLarger261
import SecDisjoint261

open Set Filter Function
open scoped Topology
noncomputable section

namespace Chambers.Wheel
open Chambers.Affine
variable {f g k n : Coeff} {K H S : Set Plane} {p : Plane}
theorem Bands.no_larger_signed (b : Bands f g k K H) (h : Sct.DoubleTrap f)
    (hn : Guard n S) (he : Enters f n S) (hp : RadialPull f S)
    (hin : p∈inner S) (hout : p∉inner K) (hs : 0<spin f p) : False := by
  have hc : Continuous (fun f => spin f p) := by unfold spin vel hom wedge;fun_prop
  have hm := h.near.and ((b.near h.rotor).and ((he.near hn).and
    ((hp.near hn h.rotor).and (hc.continuousAt.eventually_const_lt hs))))
  have hv : Tendsto (tilt f) (𝓝 (0:Plane)) (𝓝 f) := by simpa only [tilt_base] using (tilt_cont f).tendsto 0
  obtain ⟨v,hu,hh,hb,he,hp,hs⟩ := ((h.signed.dense h.inf).and_eventually (hv.eventually hm)).exists
  have hz := (h.rotor.tilted v).base
  have hh := hh hz
  have hb := hb hz
  obtain ⟨G,hg,_,hi,_⟩ := hn.forward_shell hh.rotor hb.big he (hp hz) hb.out.exits hh.finite hin hout hs
  exact hh.no_exterior hb hu hg hi

end Chambers.Wheel

/-! A rising rotation interval at a strong source with
fixed saddle (1,0). A pair of nested candidate radii in
reverse order at two parameters traps two cycles between. -/
namespace Chambers.Sct
open Chambers.Affine Wheel
open Node.Elliptic (Sole)

structure Route where
  F : ℝ → Coeff
  top : ℝ
  cont : Continuous F
  sole : ∀ t∈Ioo 0 top, Sole (F t)
  saddle : ∀ t∈Ioo 0 top, vel (F t) (peg 1)=0
  rotor : ∀ t∈Ioo 0 top, Rotor (F t)
  trace : ∀ t∈Ioo 0 top, 0<tr (F t) 0
  good : ∀ t∈Ioo 0 top, ¬badInfinity (F t)
  lead : ∀ t∈Ioo 0 top, leadingTag (F t)=0
  sector : ∀ t∈Ioo 0 top, Sector (F t)
  turn : ∀ t∈Ioo 0 top, ∀ s∈Ioo 0 top, t<s → Turns (F s) (F t)

namespace Route
variable (L : Route) {t s u v r x y : ℝ} {K H : Set Plane}
abbrev interval := Ioo 0 L.top

structure Crossing (t x : ℝ) (K : Set Plane) : Prop where
  ht : t∈L.interval
  positive : 0<x
  periodic : (field (L.F t)).PeriodicOrbit K
  rim : peg x∈Wheel.rim K

def Ok (t : ℝ) := ∃ u x K v y H, L.Crossing u x K ∧ L.Crossing v y H ∧ u<t ∧ t<v ∧ y<x

theorem speed (ht : t∈L.interval) (hr : r∈Ioo (0:ℝ) 1) : 0<spin (L.F t) (peg r) := by
  have hs : spin (L.F t) (peg 1)=0 := by simp [spin,L.saddle _ ht,wedge]
  have hi := (L.rotor _ ht).inner (show peg 1≠0 by simp [peg]) hs.ge hr
  simpa only [peg_scale,mul_one] using hi

theorem guard (ht : t∈L.interval) (h : (field (L.F t)).PeriodicOrbit K) : Guard (L.F t) K :=
  periodic_guard (L.rotor _ ht) (L.sole _ ht).2.1 h ((L.sole _ ht).surrounds _ h)

theorem crossing (ht : t∈L.interval) (h : (field (L.F t)).PeriodicOrbit K) : ∃ x, L.Crossing t x K := by
  obtain ⟨x,hx,hh⟩ := (L.guard ht h).peg
  exact ⟨x,ht,hx,h,hh⟩

variable {L}
theorem Crossing.guard (h : L.Crossing t x K) : Guard (L.F t) K := L.guard h.ht h.periodic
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

theorem Ok.double (h : L.Ok t) : DoubleTrap (L.F t) := by
  have ht := h.valid
  obtain ⟨_,_,_,_,_,_,a,b,u,v,q⟩ := h
  exact ⟨L.sole _ ht,L.rotor _ ht,L.trace _ ht,L.good _ ht,L.sector _ ht,L.lead _ ht,_,_,_,_,a.bands b u v q⟩

theorem Ok.positive (h : L.Ok t) : 0<tr (L.F t) (peg 1) :=
  h.double.same_trace (L.saddle _ h.valid)

theorem Ok.terminal (h : L.Ok t) (k : L.Crossing u x K) (hts : t≤s) (hsu : s<u) : L.Ok s := by
  have hd := h.double
  have ht := h.valid
  obtain ⟨v,y,H,w,z,G,a,b,hv,hw,hz⟩ := h
  have htu := hts.trans_lt hsu
  have he := L.turn _ ht _ k.ht htu
  have hxy : x<y := by
    rcases lt_or_gt_of_ne (a.separate k (hv.trans htu)) with h₁|h₁
    · exact ((a.bands b hv hw hz).no_larger_signed hd k.guard (he.enters k.regular)
        (he.pull k.guard k.regular) (peg_lt k.rim a.positive h₁) (fun h => inner_ne h a.rim.1)
        (L.speed ht ⟨a.positive,a.below⟩)).elim
    exact h₁
  exact ⟨v,y,H,u,x,K,a,k,hv.trans_le hts,hsu,hxy⟩

theorem Ok.between (h : L.Ok t) (k : L.Ok u) (hs : s∈Icc t u) : L.Ok s := by
  obtain ⟨_,_,_,_,_,_,_,b,_,hv,_⟩ := k
  exact h.terminal b hs.1 (hs.2.trans_lt hv)

end Route
end Chambers.Sct

/-! The terminal interval criterion is equivalent to an
open double trap. Any field with two hyperbolic periodic
images in such a rotation family passes the criterion. -/
namespace Chambers.Sct.Route
open Chambers.Wheel Chambers.Affine
open Node.Elliptic (Related)
variable {L : Route} {t s x y : ℝ} {K H : Set Plane}

theorem ok_of_bands (ht : t∈L.interval) (h : DoubleTrap (L.F t)) : L.Ok t := by
  obtain ⟨g,k,K,H,b⟩ := h.bands
  have hnear : ∀ᶠ u in 𝓝 t, u∈L.interval ∧ Bands (L.F u) g k K H := by
    filter_upwards [isOpen_Ioo.eventually_mem ht,(L.cont.tendsto t).eventually (b.near h.rotor)] with u hu hb
    exact ⟨hu,hb (L.sole _ hu).1⟩
  obtain ⟨u,hu,ht',bu⟩ := ((eventually_mem_nhdsWithin (s:=Iio t)).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,hv,hv',bv⟩ := ((eventually_mem_nhdsWithin (s:=Ioi t)).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hfin (s) (hs : s∈L.interval) := Zeros.finite (leading_of_good_infinity (L.good _ hs)) (L.sole _ hs).simple
  obtain ⟨p,hp,hm,hp'⟩ := bu.point
  obtain ⟨G,hG,_,hg,_⟩ := bu.big.push_shell (L.rotor _ ht') bu.small bu.out.exits bu.push bu.inc
    (hfin _ ht') hm (fun e => inner_ne e hp) hp'
  obtain ⟨J,hJ,hj,_⟩ := bv.small.pull_orbit (L.rotor _ hv') bv.inc bv.pull (L.trace _ hv') (L.sole _ hv').2.1 (hfin _ hv')
  obtain ⟨x,hx⟩ := L.crossing ht' hG
  obtain ⟨y,hy⟩ := L.crossing hv' hJ
  refine ⟨u,x,G,v,y,J,hx,hy,hu,hv,?_⟩
  by_contra! hn
  have he := inner_scale (hj hy.rim.1) ⟨(div_pos hx.positive hy.positive).le,(div_le_one hy.positive).mpr hn⟩
  rw [peg_scale,div_mul_cancel₀ _ hy.positive.ne'] at he
  exact hg hx.rim.1 he

theorem Crossing.near (h : L.Crossing t x K) (hk : (field (L.F t)).hyperbolic K)
    {I : Set ℝ} (hi : IsOpen I) (hx : x∈I) : ∀ᶠ u in 𝓝 t, ∃ r∈I, ∃ G, L.Crossing u r G := by
  have he := h.guard.window h.periodic hk h.positive h.rim hi hx
  filter_upwards [(L.cont.tendsto t).eventually he,isOpen_Ioo.eventually_mem h.ht] with u hu ht
  obtain ⟨r,hr,hp,G,hG,_,hg⟩ := hu (L.sole _ ht) (L.rotor _ ht)
  exact ⟨r,hr,G,ht,hp,hG,hg⟩

theorem ordered_ok (h : L.Crossing t x K) (k : L.Crossing t y H)
    (ha : (field (L.F t)).hyperbolic K) (hb : (field (L.F t)).hyperbolic H) (he : y<x) : L.Ok t := by
  obtain ⟨c,hc,hc'⟩ := exists_between he
  obtain ⟨u,hu,r,hr,G,hG⟩ := ((eventually_mem_nhdsWithin (s:=Iio t)).and
    ((h.near ha isOpen_Ioi hc').filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,hv,s,hs,J,hJ⟩ := ((eventually_mem_nhdsWithin (s:=Ioi t)).and
    ((k.near hb isOpen_Iio hc).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,_,_,_,_,_,hG,hJ,hu,hv,lt_trans hs hr⟩

theorem ok_of_pair (ht : t∈L.interval) (hg : (field (L.F t)).PeriodicOrbit K)
    (hh : (field (L.F t)).PeriodicOrbit H) (hne : K≠H)
    (ha : (field (L.F t)).hyperbolic K) (hb : (field (L.F t)).hyperbolic H) : L.Ok t := by
  obtain ⟨x,h⟩ := L.crossing ht hg
  obtain ⟨y,k⟩ := L.crossing ht hh
  rcases lt_trichotomy y x with he|he|he
  · exact ordered_ok h k ha hb he
  · subst y; exact (hne (hg.eq_of_mem hh h.rim.1 k.rim.1)).elim
  exact ordered_ok k h hb ha he

theorem ok_of_count (ht : t∈L.interval) (hf : L.F t∈U) (h : (sizes (L.F t) 0).2=2) : L.Ok t := by
  have hn : ¬((field (L.F t)).nest 0).Subsingleton := by
    rw [←encard_le_one_iff_subsingleton]
    change ¬(sizes (L.F t) 0).2≤1
    rw [h];norm_num
  obtain ⟨G,hG,H,hH,hne⟩ := Set.not_subsingleton_iff.mp hn
  exact ok_of_pair ht hG.1.1 hH.1.1 hne (Return.orbit_hyperbolic (nonneutral hf) hG.1.1)
    (Return.orbit_hyperbolic (nonneutral hf) hH.1.1)

theorem Ok.same {f : Coeff} (h : L.Ok t) (k : L.Ok s) (hf : Related f (L.F t)) :
    Related f (L.F s) := by
  have hh : ∀ a∈L.F '' Icc (min t s) (max t s), DoubleTrap a := by
    rintro _ ⟨u,hu,rfl⟩
    rcases le_total t s with ht|ht
    · rw [min_eq_left ht,max_eq_right ht] at hu; exact (h.between k hu).double
    rw [min_eq_right ht,max_eq_left ht] at hu;exact (k.between h hu).double
  exact wall hf (isPreconnected_Icc.image _ L.cont.continuousOn) (fun _ h => (hh _ h).localClass)
    (mem_image_of_mem _ ⟨min_le_left ..,le_max_left ..⟩) (mem_image_of_mem _ ⟨min_le_right ..,le_max_right ..⟩)

end Chambers.Sct.Route

/-! Propagation over a connected family of rotation
intervals. No choice of continuous lift of the parameter
is necessary: locally the same parameter works. -/
namespace Chambers.Sct.Route
open Node.Elliptic (Related)

def Works (L : Route) := ∃ t, L.Ok t
def Chooses (L : Route) (f : Coeff) := ∃ t, L.Ok t ∧ Related f (L.F t)

variable {L : Route} {t : ℝ} {f g : Coeff}
theorem Chooses.branch (h : L.Chooses f) (ht : L.Ok t) : Related f (L.F t) := by
  obtain ⟨u,hu,hf⟩ := h
  exact hu.same ht hf

theorem Works.chooses (h : L.Works) : ∃ f, L.Chooses f := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨f,hf⟩ := ht.double.localClass.2
  exact ⟨f,t,ht,hf⟩

theorem Chooses.prepend (h : L.Chooses g) (hj : JoinedIn U f g) : L.Chooses f := by
  obtain ⟨t,ht,hh⟩ := h
  exact ⟨t,ht,hh.prepend hj⟩

theorem Chooses.unique (h : L.Chooses f) (k : L.Chooses g) : JoinedIn U f g := by
  obtain ⟨t,ht,hf⟩ := h
  exact hf.unique (k.branch ht) ht.double.localClass.1

theorem Ok.chosen (h : L.Ok t) (hf : L.F t∈U) : L.Chooses (L.F t) := by
  obtain ⟨g,hg⟩ := h.double.localClass.2
  have he := hg.self_of_nhds ⟨h.double.sole.1,h.double.trace⟩ hf
  exact ⟨t,h,hg.prepend he.symm⟩

variable {X : Type*} [TopologicalSpace X] {φ : X → Route} {x y : X}

def Varies (φ : X → Route) :=
  ∀ x t, t∈(φ x).interval → (∀ᶠ y in 𝓝 x, t∈(φ y).interval) ∧ ContinuousAt (fun y => (φ y).F t) x

theorem Chooses.near (h : (φ x).Chooses f) (hc : Varies φ) :
    ∀ᶠ y in 𝓝 x, (φ y).Chooses f := by
  obtain ⟨t,ht,hf⟩ := h
  obtain ⟨hh,ha⟩ := hc _ _ ht.valid
  filter_upwards [hh,ha.eventually hf.near,ha.eventually ht.double.near] with y hy hg hd
  exact ⟨t,ok_of_bands hy (hd ((φ y).sole _ hy).1),hg⟩

theorem Chooses.transfer (h : (φ x).Chooses f) (hc : Varies φ) {W : Set X}
    (hw : IsPreconnected W) (hh : ∀ x∈W, (φ x).Works) (hx : x∈W) (hy : y∈W) :
    (φ y).Chooses f := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hw
  let a := fun x : W => (φ x).Chooses f
  have he : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq a).mpr
    intro x
    obtain ⟨b,hb⟩ := (hh x x.2).chooses
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (hb.near hc)] with y hy
    exact propext ⟨fun hh => hb.prepend (hh.unique hy),fun hh => hy.prepend (hh.unique hb)⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩).mp h

end Chambers.Sct.Route

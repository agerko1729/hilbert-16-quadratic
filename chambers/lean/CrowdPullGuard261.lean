import CrowdPullRate261

/-! A nonlinear change of coordinates is used only on an
open slab. The compact image of the old closed disk
prevents escape through the boundary of that slab. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
variable {f g : Coeff} {K J : Set Plane} {x v : ℝ→Plane} {a b : ℝ}

theorem no_exit (h : Guard f K) (hab : a<b) (hm : ∀p∈rim K,vel f p≠0)
    (hx : ∀t∈Icc a b, HasDerivAt x (v t) t ∧ ContinuousAt v t ∧ 0≤wedge (vel f (x t)) (v t))
    (hp : ∀t∈Ico a b,x t∈inner K) (hr : x b∈rim K) : False := by
  have he := (h.moving hr).resolve_right (hm _ hr)
  have hne : x b≠0 := fun e=>hm _ hr (by rw [e,h.base])
  let B : Face := ⟨x b,hne⟩
  have hx' := (hx b (right_mem_Icc.mpr hab.le)).1.continuousAt
  have hX : 0<B.X (x b) := by rw [show x b=B.e from rfl,B.x_mid];exact zero_lt_one
  have hwall : B.boundary h (B.u (x b))=x b := by
    rw [show x b=B.e from rfl,B.u_mid,B.mid_wall h hr]
  have hu := (B.cont_u hX.ne').comp hx'
  have hc := ((spin_cont f).comp (B.continuous_boundary h)).continuousAt.comp hu
  have ht : ∀ᶠ t in 𝓝 b, 0<B.X (x t) ∧ 0<spin f (B.boundary h (B.u (x t))) ∧ 0<spin f (x t) :=
    ((B.cont_x.continuousAt.comp hx').eventually_mem (Ioi_mem_nhds hX)).and
      ((hc.eventually_mem (Ioi_mem_nhds (show 0<spin f (B.boundary h (B.u (x b))) by rwa [hwall]))).and
        (((spin_cont f).continuousAt.comp hx').eventually_mem (Ioi_mem_nhds he)))
  obtain ⟨r,s,hh,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hab hh.1)
  have h₁ := ((le_max_left a r).trans_lt hu).le
  have h₂ := (le_max_right a r).trans_lt hu
  have hk (t : ℝ) (h₃ : t∈Icc u b) := ht ⟨h₂.trans_le h₃.1,h₃.2.trans_lt hh.2⟩
  have hA (t : ℝ) (h₃ : t∈Icc u b) : 0<B.angular f (B.X (x t)) (B.u (x t)) := by
    have hz := hk t h₃
    apply B.positive h.toRotor
    rw [←B.coords hz.1.ne'];exact hz.2.2
  have hs (t : ℝ) (ht : t∈Icc u b) := hx t ⟨h₁.trans ht.1,ht.2⟩
  obtain ⟨k,hk',hv⟩ := weighted (v:=rayGap B h ∘ x) (c:=fun t=>reference B h (x t) (v t)) hu'.le
    (fun t ht=>(reference_cont B h (hs t ht).1.continuousAt (hs t ht).2.1 (hk t ht).1
      (hk t ht).2.1 (hA t ht)).continuousWithinAt)
    (fun t ht=>control B h (hs t ht).1 (hk t ht).1 (hk t ht).2.1 (hA t ht) (hs t ht).2.2)
  have hv₁ : rayGap B h (x u)<0 := sub_neg.mpr ((B.inside h (hk u (left_mem_Icc.mpr hu'.le)).1).mp (hp u ⟨h₁,hu'⟩))
  have hv₂ : rayGap B h (x b)=0 := sub_eq_zero.mpr ((B.is_rim h hX).mp hr)
  exact (hv.trans_lt (mul_neg_of_pos_of_neg hk' hv₁)).ne hv₂

structure Slab (J : Set Plane) where
  send : Plane→Plane
  back : Plane→Plane
  openJ : IsOpen J
  fw : MapsTo send J J
  bw : MapsTo back J J
  left : ∀p∈J,back (send p)=p
  right : ∀p∈J,send (back p)=p
  forward : ContinuousOn send J
  backward : ContinuousOn back J
  base : send 0=0

namespace Slab
variable (P : Slab J) (h : Guard f K)
def closed (K : Set Plane) := P.send '' closure (inner K)
def inside (K : Set Plane) := J ∩ P.back ⁻¹' inner K

include h in
theorem compact (hc : closure (inner K)⊆J) : IsCompact (P.closed K) :=
  h.compact_inner.image_of_continuousOn (P.forward.mono hc)
include h in
theorem isOpen : IsOpen (P.inside K) :=
  P.backward.isOpen_inter_preimage P.openJ (inner_open h.finiteSize.isClosed)
theorem nested : P.inside K⊆P.closed K :=
  fun p hp => ⟨P.back p,subset_closure hp.2,P.right p hp.1⟩
theorem pull (hc : closure (inner K)⊆J) {p : Plane} (hp : p∈P.closed K) :
    p∈J ∧ P.back p∈closure (inner K) := by
  obtain ⟨v,hv,rfl⟩ := hp
  exact ⟨P.fw (hc hv),by rwa [P.left v (hc hv)]⟩

include h in
theorem stays (hc : closure (inner K)⊆J) (hm : ∀p∈rim K,vel f p≠0)
    (hs : Continuous x) (ha : x a∈P.inside K) (hab : a≤b)
    (hw : ∀t,x t∈P.closed K → HasDerivAt (P.back ∘ x) (v t) t ∧
      ContinuousAt v t ∧ 0≤wedge (vel f (P.back (x t))) (v t)) :
    x b∈P.inside K := by
  by_contra hn
  let T := Icc a b ∩ x ⁻¹' (P.inside K)ᶜ
  have hT : IsCompact T := isCompact_Icc.inter_right ((P.isOpen h).isClosed_compl.preimage hs)
  obtain ⟨r,⟨hr,hr'⟩,hmin⟩ := hT.exists_isLeast ⟨b,⟨hab,le_rfl⟩,hn⟩
  have har := hr.1.lt_of_ne (fun e=>hr' (e ▸ ha))
  have hp (t : ℝ) (ht : t∈Ico a r) : x t∈P.inside K := by
    by_contra he
    exact ht.2.not_ge (hmin ⟨⟨ht.1,ht.2.le.trans hr.2⟩,he⟩)
  have he : x r∈P.closed K := by
    apply (P.compact h hc).isClosed.mem_of_tendsto ((hs.tendsto r).mono_left (nhdsWithin_le_nhds (s:=Iio r)))
    filter_upwards [Ioo_mem_nhdsLT har] with t ht
    exact P.nested (hp _ ⟨ht.1.le,ht.2⟩)
  obtain ⟨hu,hv⟩ := P.pull hc he
  have hwall := (h.closure_cases hv).resolve_left (fun h₁=>hr' ⟨hu,h₁⟩)
  refine no_exit (x:=P.back ∘ x) (v:=v) h har hm ?_ (fun t ht=>(hp t ht).2) hwall
  intro t ht
  rcases ht.2.eq_or_lt with rfl|ht'
  · exact hw _ he
  exact hw _ (P.nested (hp t ⟨ht.1,ht'⟩))

end Slab
end Chambers.Fence.Crowd

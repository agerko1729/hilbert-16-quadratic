import SctGlidePast261
import SctGlideWide261

/-! Recovery of an outer trap and continuation
    of the occupied chamber along an interval
    with strict comparison jets. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Glide
open Wheel Cut
open Node.Elliptic (Related)
variable {P : Base} {f g : Coeff}

theorem plus_occupied (h : Constrict.Route g) (hc : ¬circuit g) (hf : Related f g)
    (ho : (field f).cycles.encard=1) :
    ∀ᶠ k in 𝓝 g,k∈Hopf.plus → ∃ J,(field k).PeriodicOrbit J ∧ FourCycles.Surrounds J 0 := by
  filter_upwards [Bridge.clear h.sole h.inf hc,h.sole.near (leading_of_good_infinity h.inf),hf]
    with k hh hs hf ht
  have hs:=hs ht.1
  obtain ⟨ha,hb,hc⟩:=hh ht
  by_cases hn : neutral k
  · obtain ⟨z,r,hz,_⟩:=hn
    exact ⟨_,hz.projects,hs.surrounds _ hz.projects⟩
  have hu : k∈U:=(regular_iff k).mpr (fun e=>e.elim ha fun e=>e.elim hb fun e=>e.elim hn hc)
  have he:=Node.Elliptic.one_at (hf ht hu) hs ho
  exact (regular_forced hu ht.1 (he.trans_ne one_ne_zero)).self_of_nhds ht.1

theorem recover (h : Constrict.Route g) (hc : ¬circuit g) (hf : Related f g)
    (ho : (field f).cycles.encard=1) : Constrict.Stored g := by
  have hv:=plus_occupied h hc hf ho
  obtain ⟨d,hd,he,ha⟩ := (eventually_mem_nhdsWithin.and
    ((bias_limit g 1).eventually (hv.and (h.sole.near (leading_of_good_infinity h.inf))))).exists
  simp only [one_mul] at he ha
  have hr:=h.rotor.biased d
  have ht : 0<tr (bias g d) 0:=by rw [bias_tr];exact add_pos_of_nonneg_of_pos h.trace (mul_pos two_pos hd)
  obtain ⟨J,hJ,hs⟩:=he ⟨hr.base,ht⟩
  have hn := periodic_guard hr (ha hr.base).2.1 hJ hs
  have hm := RegularRim.of_orbit hJ
  have hu : Out (bias g d) g J := fun p _ => ⟨d,hd,bias_vel ..⟩
  exact ⟨h,hc,_,_,hn,hu.enters hn hm,hu.pull hn hm⟩

def Ready (P : Base) := FieldGap P ∧ Constrict.Route P.W
def Own (f : Coeff) (P : Base) := Related f P.W ∧ Keeps P
def Safe (P : Base) := SimpleZeros P.W ∧ ¬badInfinity P.W ∧ ¬circuit P.W

theorem open_safe : IsOpen {P | Safe P} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro P ⟨hh,hi,hc⟩
  have he:=Base.contW.tendsto P
  filter_upwards [he.eventually (good_infinity_persists hi),he.eventually (Limit.simple_no_circuit hh hi hc),
    he.eventually (Zeros.simple_persists (leading_of_good_infinity hi) hh)] with Q hi hc hh
  exact ⟨hh,hi,hc⟩

theorem arrives {s t : ℝ} {L : ℝ→Base} (ht : s≤t)
    (hc : ContinuousOn L (Icc s t)) (ha : ∀ x∈Icc s t,Ready (L x)) (hh : ∀ x∈Icc s t,Safe (L x))
    (hs : Own f (L s)) (ho : (field f).cycles.encard=1) : Own f (L t) := by
  let F:=Base.W ∘ L
  have hv : Related f (L t).W := by
    apply Sct.wall hs.1 (isPreconnected_Icc.image _ (Base.contW.comp_continuousOn hc)) _
      (mem_image_of_mem F (left_mem_Icc.mpr ht)) (mem_image_of_mem F (right_mem_Icc.mpr ht))
    rintro _ ⟨x,hx,rfl⟩
    have h:=(ha _ hx).2
    exact h.excluded.localClass h.sole h.inf (hh _ hx).2.2 h.trace
  have he:=ha _ (right_mem_Icc.mpr ht)
  exact ⟨hv,he.1,recover he.2 (hh _ (right_mem_Icc.mpr ht)).2.2 hv ho⟩

theorem passage {s t : ℝ} {L : ℝ→Base} (ht : s≤t)
    (hc : ContinuousOn L (Icc s t)) (ha : ∀ x∈Icc s t,Ready (L x))
    (he : ∀ x∈Ioc s t,∃ E V,HasDerivAt (fun r=>L (x-r)) E 0 ∧ works (L x) E V)
    (hs : Own f (L s)) (ho : (field f).cycles.encard=1) : Own f (L t) := by
  apply arrives ht hc ha _ hs ho
  by_contra! hn
  obtain ⟨x,hx,hn⟩:=hn
  let T:=Icc s t∩L ⁻¹' {P|Safe P}ᶜ
  have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc open_safe.isClosed_compl) inter_subset_left
  obtain ⟨u,⟨hu,he'⟩,hm⟩:=hT.exists_isLeast ⟨x,hx,hn⟩
  have hf : Safe (L s):=⟨hs.2.2.sole.simple,hs.2.2.inf,hs.2.2.safe⟩
  have hh : s<u := hu.1.lt_of_ne (fun e=>he' (e ▸ hf))
  obtain ⟨E,V,hd,hV⟩:=he _ ⟨hh,hu.2⟩
  have hp:=ha u hu
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), Keeps (L (u-t)) := by
    filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (u-s) from Ioo_mem_nhdsGT (sub_pos.mpr hh)] with r hr
    have hx : Icc s (u-r)⊆Icc s t:=Icc_subset_Icc le_rfl ((sub_le_self _ hr.1.le).trans hu.2)
    have hi : ∀ v∈Icc s (u-r),Safe (L v):=by
      intro v hv
      by_contra! hn
      exact (hv.2.trans_lt (sub_lt_self u hr.1)).not_ge (hm ⟨hx hv,hn⟩)
    exact (arrives (by linarith only [hr.2]) (hc.mono hx) (fun _ h=>ha _ (hx h)) hi hs ho).2
  have hno:=hV.clear hp.1 hp.2 (by simp) hd hv.frequently
  exact he' ⟨hp.2.sole.simple,hp.2.inf,hno⟩
end Chambers.Sct.Glide

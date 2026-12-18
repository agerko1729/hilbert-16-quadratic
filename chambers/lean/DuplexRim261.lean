import DuplexRadii261

/-! An outer displacement sign acts as the parity invariant
even at a multiple return. The comparison interval is compact. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Parity
open FourCycles.Confinement (HasRay disk_return sink_sign rayDisp)
open Offset (Raw)
variable {p : Raw} {f : Coeff} {m n : Plane} {L R r : ℝ}

structure Band (f : Coeff) (m : Plane) (L R : ℝ) : Prop where
  zero : vel f m=0
  order : L<R
  inner : mapD f m L<0
  rays : ∀x∈Icc L R, HasRay (field f) m x
  full : hits f m⊆Ioo L R

theorem band (h : Ends p m n) (ht : tr p.make m<0) (hr : (hits p.make m).Nonempty) :
    ∃L R,Band p.make m L R := by
  have hg := good h hr.choose_spec
  have hc := Ascend.hit_count hg (horiz p) ((field_trace _ _).trans_ne ht.ne)
  have hk := (finite_of_encard_le_coe (hc.trans ((FourCycles.theorem_1_1 _).1 m))).isCompact
  obtain ⟨a,ha,ha'⟩ := hk.exists_isMinOn hr continuous_id.continuousOn
  obtain ⟨b,hb,hb'⟩ := hk.exists_isMaxOn hr continuous_id.continuousOn
  have hab : a≤b := ha' hb
  obtain ⟨G,hG,hp⟩ := point h.top hb
  have hv := disk_return hG (marked h hG hp) hg.1 (horiz p) hb.1.pos hp
  have hr : ∀ᶠ x in 𝓝 b, HasRay (field p.make) m x :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hb.1.family hg.1).2
  obtain ⟨l,r,hlr,hv'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hr
  obtain ⟨R,hR,hR'⟩ := exists_between hlr.2
  have hneg : ∀ᶠ x in 𝓝 (0:ℝ), HasRay (field p.make) m x → mapD p.make m x<0 :=
    sink_sign ⟨hg,(field_trace _ _).trans_lt ht⟩
  obtain ⟨L,hL,hL'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 a from Ioo_mem_nhdsGT ha.1.pos).and
    (hneg.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨L,R,h.top,(hL.2.trans_le hab).trans hR,hL' (hv _ ⟨hL.1,hL.2.le.trans hab⟩),?_,
    fun _ hx => ⟨hL.2.trans_le (ha' hx),(hb' hx).trans_lt hR⟩⟩
  intro x hx
  rcases le_or_gt x b with he|he
  · exact hv _ ⟨hL.1.trans_le hx.1,he⟩
  exact hv' ⟨hlr.1.trans he,hx.2.trans_lt hR'⟩

theorem family (hz : vel f m=0) (hr : HasRay (field f) m r) :
    ContinuousAt (fun u : Coeff × ℝ => mapD u.1 m u.2) (f,r) ∧
      (∀ᶠ u : Coeff × ℝ in 𝓝 (f,r),HasRay (field u.1) m u.2) := by
  let a (u : Coeff × ℝ) := ((FourCycles.Flow.coefficients (field u.1),m),u.2)
  have ha : Continuous a := ((Affine.physical_params.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd
  have hh := hr.family ((field_eval _ _).trans hz)
  have hs := hh.1.continuousAt.comp (f:=a) (x:=(f,r)) ha.continuousAt
  have ht := ha.continuousAt (x:=(f,r)) |>.eventually hh.2
  exact ⟨by simpa only [a,Function.comp_def,rayDisp,FourCycles.Flow.field_coefficients] using hs,
    by simpa only [a,FourCycles.Flow.field_coefficients] using ht⟩

theorem Band.cont (b : Band f m L R) : ContinuousOn (mapD f m) (Icc L R) := by
  intro x hx
  exact (((b.rays x hx).regular ((field_eval _ _).trans b.zero)).1.sub analyticAt_id).continuousAt.continuousWithinAt

theorem Band.out (b : Band f m L R) : mapD f m R≠0 :=
  fun he => lt_irrefl R (b.full ⟨b.rays R (right_mem_Icc.mpr b.order.le),he⟩).2

theorem Band.near (b : Band p.make m L R) (h : Ends p m n) (ht : tr p.make m≠0) :
    ∀ᶠ g in 𝓝 p.make,vel g m=0 → Band g m L R ∧ (0<mapD g m R ↔ 0<mapD p.make m R) := by
  have he : ∀ᶠ g in 𝓝 p.make,∀ x∈Icc L R,HasRay (field g) m x :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun x hx => (family b.zero (b.rays x hx)).2)
  have hc (x : ℝ) (hx : x∈Icc L R) : ContinuousAt (fun g => mapD g m x) p.make :=
    (family b.zero (b.rays x hx)).1.comp (f:=fun g => (g,x)) (x:=p.make) (by fun_prop)
  have ha := (hc L (left_mem_Icc.mpr b.order.le)).eventually_mem (Iio_mem_nhds b.inner)
  have hr := hc R (right_mem_Icc.mpr b.order.le)
  have hd : ∀ᶠ g in 𝓝 p.make,0<mapD g m R ↔ 0<mapD p.make m R := by
    rcases lt_or_gt_of_ne b.out with hi|hi
    · filter_upwards [hr.eventually_mem (Iio_mem_nhds hi)] with g hg
      exact iff_of_false (not_lt_of_ge hg.le) hi.not_gt
    filter_upwards [hr.eventually_mem (Ioi_mem_nhds hi)] with g hg
    exact iff_of_true hg hi
  filter_upwards [he,ha,hd,trap h ht isOpen_Ioo b.full] with g h₁ h₂ h₃ h₄ h₅
  exact ⟨⟨h₅,b.order,h₂,h₁,h₄ h₅⟩,h₃⟩
end Chambers.Fence.Parity
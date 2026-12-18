import NeutralFlux261
import Sections261

/-! A nearby periodic image of nearby period gives a fixed
point of the same section return. The period coordinate is
retained for the later countability argument. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace FourCycles.Retention.Section
variable {F : Field} {Γ : Orbit} (S : Section F Γ)

theorem realizes : ∃ z : ℝ → Plane, F.Solution z ∧ Periodic z S.T ∧ Γ ⊆ range z := by
  let x := S.arc (origin F)
  have hz : x S.T=x 0 := by
    unfold x;rw [S.arc_origin ⟨S.pos.le,le_rfl⟩,S.arc_origin ⟨le_rfl,S.pos.le⟩,S.start,S.stop]
  have hd (t : ℝ) (ht : t ∈ Icc 0 S.T) : HasDerivAt x (F.eval (x t)) t := by
    have hu : t ∈ Ioo (-S.flow.δ) (S.T+S.flow.δ) := by constructor <;> linarith [S.flow.pos,ht.1,ht.2]
    exact (S.near_regular.self_of_nhds.2 t hu).2
  obtain ⟨z,hz,ht,he,_⟩ := Field.extend_closed S.pos hz hd
  refine ⟨z,hz,ht,?_⟩
  intro q hq
  obtain ⟨u,hu,rfl⟩ := S.image.symm.subset hq
  exact ⟨u,(he hu).trans (S.arc_origin hu)⟩

theorem crossing_time :
    ∀ᶠ v : Input × ℝ in 𝓝 (origin F,S.T),
      S.B.height (S.arc v.1 v.2)=0 → v.2=S.time v.1 := by
  let p := origin F
  let H := S.B.height ∘ uncurry S.arc
  have hq : S.arc p S.T=S.B.pt := (S.arc_origin ⟨S.pos.le,le_rfl⟩).trans S.stop
  have hh : H (p,S.T)=0 := by change S.B.height (S.arc p S.T)=0;rw [hq,←S.B.point_zero,S.B.height_point]
  obtain ⟨ha,hd⟩ := S.near_regular.self_of_nhds.2 S.T
    ⟨by linarith [S.pos,S.flow.pos],lt_add_of_pos_right _ S.flow.pos⟩
  have hc : ContDiffAt ℝ 1 H (p,S.T) :=
    (S.B.smooth_height.of_le le_top).contDiffAt.comp _ ha.contDiffAt
  have hv : fderiv ℝ H (p,S.T) (0,1) ≠ 0 := by
    have h := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt S.T
      ((hasDerivAt_const S.T p).prodMk (hasDerivAt_id S.T))
    rw [h.unique (S.B.heightD hd)]
    change wedge (F.eval (S.arc p S.T)) S.B.dir ≠ 0
    rw [hq,←S.vel,S.B.normal]
    exact S.B.norm_pos.ne'
  have hi : ((fderiv ℝ H (p,S.T)).comp (ContinuousLinearMap.inr ℝ Input ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hv),?_⟩
    ext;simp
  let φ := hc.implicitFunction one_ne_zero hi
  have hφ : ∀ᶠ v in 𝓝 (p,S.T), H v=0 → φ v.1=v.2 :=
    (hc.eventually_apply_eq_iff_implicitFunction one_ne_zero hi).mono fun _ h hz => h.mp (hz.trans hh.symm)
  have ht : Tendsto (fun x => (x,S.time x)) (𝓝 p) (𝓝 (p,S.T)) :=
    tendsto_id.prodMk_nhds (S.time_origin ▸ S.analytic_time.continuousAt.tendsto)
  have he : ∀ᶠ u in 𝓝 p, φ u=S.time u := by
    filter_upwards [ht.eventually hφ,S.near_first] with u hu hh
    apply hu
    change S.B.height (S.arc u (S.time u))=0
    rw [←hh.2.1,S.B.height_point]
  filter_upwards [hφ,(continuous_fst.tendsto (p,S.T)).eventually he] with u hu he hz
  exact (hu hz).symm.trans he

theorem period_root :
    ∀ᶠ v : Input × ℝ in 𝓝 (origin F,S.T), ∀ z, (Flow.field v.1.1).Solution z →
      Periodic z v.2 → S.B.point v.1.2 ∈ range z → S.disp v.1=0 := by
  have hl := continuous_fst.tendsto (origin F,S.T)
  have hv : S.T ∈ Ioo 0 (S.T+S.flow.δ) := ⟨S.pos,lt_add_of_pos_right _ S.flow.pos⟩
  filter_upwards [S.crossing_time,hl.eventually S.near_regular,hl.eventually S.near_first,
    (continuous_snd.tendsto (origin F,S.T)).eventually (isOpen_Ioo.mem_nhds hv)] with v he hr hh ht z hz hp hx
  obtain ⟨u,hu⟩ := hx
  have hd (t) (ht' : t ∈ Icc 0 v.2) := (hr.2 t
    ⟨(neg_neg_of_pos S.flow.pos).trans_le ht'.1,ht'.2.trans_lt ht.2⟩).2
  have H := Field.segment_unique hd (fun t _ => hz.shift u t) (by simp [hr.1,hu])
  have ha : S.arc v.1 v.2=S.B.point v.1.2 := by
    rw [H ⟨ht.1.le,le_rfl⟩];change z (v.2+u)=_;rw [add_comm,hp,hu]
  have ht := he (by rw [ha,S.B.height_point])
  rw [ht,←hh.2.1] at ha
  exact sub_eq_zero.mpr (S.B.injective ha)

end FourCycles.Retention.Section

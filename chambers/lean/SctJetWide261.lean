import SctJetPast261

/-! A jet on the simultaneous wall controls all
    nearby regular fields if it is strict on every
    possible rim away from the weak mark. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel
variable {P E : Base} {V : Plane→Plane} {x : Plane} {δ : ℝ}

def validRim (P : Base) (δ : ℝ) := {p | feasible P p ∧ ‖p‖≤1 ∧ δ≤‖p‖}
def robust (P E : Base) := ∀ᶠ z : Base×Base in 𝓝 (P,E), FieldGap z.1 → ∃ V,works z.1 z.2 V

theorem closed_validRim : IsClosed {z : Base×Plane | z.2∈validRim z.1 δ} :=
  closedFeasible.inter ((isClosed_le continuous_snd.norm continuous_const).inter
    (isClosed_le continuous_const continuous_snd.norm))

theorem validRim_compact : IsCompact (validRim P δ) := by
  apply (isCompact_closedBall (0:Plane) 1).of_isClosed_subset
    (closed_validRim.preimage ((continuous_const (y:=P)).prodMk continuous_id))
  intro x hx;simpa using hx.2.1

theorem at_jet (h : checked P E V x) :
    ∀ᶠ z : (Base×Base)×Plane in 𝓝 ((P,E),x),checked z.1.1 z.1.2 V z.2 := by
  have hh := h.1
  have he : ContinuousAt (fun z : (Base×Base)×Plane=>reaction z.1.1 V (stage z.1.2) z.2) ((P,E),x) := by
    have hv := hh.continuousAt.comp (f:=Prod.snd) (x:=((P,E),x)) continuousAt_snd
    have hd := (hh.continuousAt_fderiv one_ne_zero).comp (f:=Prod.snd) (x:=((P,E),x)) continuousAt_snd
    have hW:=Base.contW
    simp only [stage_reaction];unfold changeAt Lyap.homD vel hom
    fun_prop
  have hc : ContinuousAt (fun z : (Base×Base)×Plane=>(z.1.1,z.2,reaction z.1.1 V (stage z.1.2) z.2)) ((P,E),x) :=
    continuousAt_fst.fst.prodMk (continuousAt_snd.prodMk he)
  exact ((continuous_snd.tendsto ((P,E),x)).eventually (hh.eventually (by simp))).and
    (hc.tendsto.eventually (open_complete.eventually_mem h.2))

theorem open_vertical : IsOpen {z : Base×Plane|vertical z.1 z.2} :=
  (isOpen_lt continuous_const continuous_snd.snd).inter
   ((isOpen_lt ((cont_lo.comp continuous_fst).mul continuous_snd.snd) continuous_snd.fst).inter
    (isOpen_lt continuous_snd.fst ((cont_hi.comp continuous_fst).mul continuous_snd.snd)))

theorem of_jets (hf : P.first<0) (h : ∀ δ>0,∃ V,vertical P (V (1,0)) ∧
    ContDiffAt ℝ 1 V (1,0) ∧ ∀ x∈validRim P δ, checked P E V x) : robust P E := by
  obtain ⟨δ,hd,h₁⟩:=cool_rim hf
  obtain ⟨V,hv,hh,hx⟩:=h _ hd
  have he : ∀ᶠ z : Base×Base in 𝓝 (P,E),∀ x∈Metric.closedBall (0:Plane) 1,
      x∈validRim z.1 δ → checked z.1 z.2 V x := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro x _
    by_cases hn : x∈validRim P δ
    · exact (at_jet (hx _ hn)).mono fun _ h _ => h
    have hc : IsClosed {z : (Base×Base)×Plane|z.2∈validRim z.1.1 δ} :=
      closed_validRim.preimage (continuous_fst.fst.prodMk continuous_snd)
    filter_upwards [hc.isOpen_compl.eventually_mem hn] with p hp he
    exact (hp he).elim
  have hc : Continuous (fun z : Base×Base=>(z.1,V (1,0))) := continuous_fst.prodMk continuous_const
  filter_upwards [he,(hc.tendsto _).eventually (open_vertical.eventually_mem hv),
    (continuous_fst.tendsto (P,E)).eventually h₁] with z he hv hs hg
  refine ⟨V,hv,hh,fun K hk x hx=>?_⟩
  have ht := radius hg hk hx
  have hu : ‖x‖≤1 := by
    unfold Affine.sq at ht
    change max |x.1| |x.2|≤1
    refine max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩) <;>
      nlinarith only [ht,sq_nonneg x.1,sq_nonneg x.2]
  exact he x (by simpa using hu) ⟨allowed hg hk (Guard.rim_closure hx),hu,(hs hg K hk x hx).le⟩

end Chambers.Sct.Cut
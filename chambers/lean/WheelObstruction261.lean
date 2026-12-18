import WheelEnclosed261
import Hopf261
import TestRaw261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K G : Set Plane} {d : ℝ}

theorem bias_limit (f : Coeff) (t : ℝ) :
    Tendsto (fun d => bias f (t*d)) (𝓝[>] (0:ℝ)) (𝓝 f) := by
  have hc : Continuous (fun d => bias f (t*d)) := (bias_cont f).comp (continuous_const.mul continuous_id)
  simpa [bias_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem weak_birth (hz : vel f 0=0) (ht : tr f 0=0) (hd : 0<det f 0)
    {t : ℝ} (hs : t*Hopf.first f 0 < 0) (hK : K ∈ 𝓝 (0:Plane)) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ G ∈ (field (bias f (t*d))).hyperbolicNest 0, G ⊆ K := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hK
  obtain ⟨_,_,hh⟩ := Hopf.cubic hz ht hd (right_ne_zero_of_mul hs.ne)
  have hu := ((bias_limit f t).prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))).eventually (hh ε hε)
  filter_upwards [hu,self_mem_nhdsWithin] with d hu hd
  have hv : tr (bias f (t*d)) 0*Hopf.first f 0 < 0 := by
    rw [bias_tr,ht]
    linarith only [mul_neg_of_neg_of_pos hs (show 0<d from hd)]
  obtain ⟨G,hG,hb,_⟩ := (hu (by simp [bias_vel,hz])).2 hv
  exact ⟨G,hG,hb.trans he⟩

theorem nearby (hl : LeadingRegular f) (hs : SimpleZeros f) (hd : 0<det f 0) :
    ∀ᶠ g in 𝓝 f, (zeros g).Finite ∧ 0 < det g 0 := by
  have hc : Continuous (fun g => det g 0) := by unfold det; fun_prop
  filter_upwards [Zeros.leading_persists hl,Zeros.simple_persists hl hs,
    hc.continuousAt.eventually_const_lt hd] with g hl hs hd
  exact ⟨Zeros.finite hl.1 hs,hd⟩

theorem unique_of_signed (hz : vel f 0=0) {s : ℝ} (he : Tests.Signed (field f) 0 s) : noPair f :=
  fun _ hG _ hJ => he.1 (he.member ((field_eval _ _).trans hz) hG.1 hG.2).1
    (he.member ((field_eval _ _).trans hz) hJ.1 hJ.2).1

theorem Guard.obstruction (h : Guard f K) (ha : Separate f K)
    (hl : LeadingRegular f) (hs : SimpleZeros f) (hd : 0<det f 0)
    (ht : tr f 0 ≤ 0)
    (hu : ∀ᶠ d in 𝓝[>] (0:ℝ), noPair (bias f (-d)))
    (hp : ((field f).hyperbolicNest 0).Nonempty ∨ (tr f 0 = 0 ∧ 0<Hopf.first f 0)) : False := by
  apply h.contradiction ht
  · have he := nearby hl hs hd
    filter_upwards [hu,(bias_limit f (-1)).eventually he,(bias_limit f (-2)).eventually he] with t ht hg hh
    rw [neg_one_mul] at hg
    exact ⟨ht,hg.1,hg.2,hh.2⟩
  apply Eventually.frequently
  rcases hp with ⟨G,⟨⟨hg,hz,hc⟩,he⟩⟩|⟨ht,hp⟩
  · obtain ⟨_,_,_,hh⟩ := Capture.uniform he hg.1 (inner_open h.finiteSize.isClosed) (h.enclosed ha hd hg.1 hc)
    filter_upwards [((physical_params.tendsto f).comp (bias_limit f (-2))).eventually hh] with t ht
    simp only [Function.comp_apply,FourCycles.Flow.field_coefficients] at ht
    obtain ⟨J,hj,_,hx,_⟩ := ht
    exact ⟨J,hj.1,hx⟩
  filter_upwards [weak_birth h.base ht hd (t:= -2) (by linarith)
    ((inner_open h.finiteSize.isClosed).mem_nhds h.origin)] with d hd
  obtain ⟨G,hg,he⟩ := hd
  exact ⟨G,hg.1.1.1,he⟩

end Chambers.Wheel

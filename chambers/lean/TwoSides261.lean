import Birth261

/-! Profiles on both sides of an isolated simple Hopf event. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Hopf
variable {f : Coeff} {p : Plane} {d : ℝ}

theorem Clean.reverse (h : Clean f p) : Clean (-f) p := by
  refine ⟨by rw [Node.neg_vel,h.zero,neg_zero],by rw [Node.neg_det]; exact h.positive,
    by rw [Node.neg_tr,h.trace,neg_zero],?_,Node.neg_infinity h.infinite,?_,?_,?_⟩
  · intro a hv
    rw [Node.neg_vel,neg_eq_zero] at hv
    rw [Node.neg_det]
    exact h.simple a hv
  · intro he
    exact h.nocircuit (by simpa only [neg_one_smul,neg_neg] using reverse_circuit he)
  · intro z T ht
    have hh := ht.reverse
    rw [neg_one_smul,neg_neg] at hh
    exact h.no_orbit _ _ hh
  · simp only [Node.neg_vel,Node.neg_det,Node.neg_tr,neg_eq_zero]
    exact h.only

theorem lifted_neg (f : Coeff) :
    Node.swapSign (lifted (-f)) = Double.attracting (lifted f) := by
  let a := fun q : Profile => (q.1,q.2.1,q.2.2.1+1,q.2.2.2)
  change Node.swapSign (a (profile (-f))) = Double.attracting (a (profile f))
  rw [Node.neg_profile]
  simp [Node.swapSign,Double.attracting,a]

theorem Clean.sink_profile (h : Clean f p) :
    ∀ᶠ w : Coeff × Plane in 𝓝 (f,p), vel w.1 w.2 = 0 → tr w.1 w.2 < 0 →
      Chambers.profile w.1 = Double.attracting (lifted f) := by
  have hc : Continuous (fun w : Coeff × Plane => (-w.1,w.2)) := by fun_prop
  filter_upwards [(hc.tendsto (f,p)).eventually h.reverse.profile] with w he hv ht
  obtain hh := he (by rw [Node.neg_vel,hv,neg_zero]) (by rw [Node.neg_tr]; exact neg_pos.mpr ht)
  rw [←lifted_neg,←hh,Node.neg_profile]
  rfl

theorem Clean.both (h : Clean f p) (hu : Local f p d) (hd : d < 0)
    (ha : 0 < (Affine.jac f p).2.1) :
    Double.newborn (lifted f) ∧ Double.vacant (Double.attracting (lifted f)) := by
  refine ⟨h.row hu hd ha rfl,?_⟩
  have he := ((detune_cont f p).tendsto 0).prodMk_nhds (tendsto_const_nhds (x:=p))
  rw [detune_start] at he
  have ht := he.eventually ((h.near hu).and h.sink_profile)
  obtain ⟨t,ht,hg,hq⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t<0 from self_mem_nhdsWithin).and
      (ht.filter_mono nhdsWithin_le_nhds)).exists
  have hv := (detune_zero f p t).trans h.zero
  have hr : tr (detune f p t) p < 0 := by rw [detune_tr,h.trace,zero_add]; exact ht
  exact ⟨_,(hg hv).1 (mul_pos_of_neg_of_neg hr hd),hq hv hr⟩

end Chambers.Hopf

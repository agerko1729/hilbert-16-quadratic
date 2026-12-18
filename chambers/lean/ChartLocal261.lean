import ChartFrame261

/-! A locally continuous choice of canonical angular coordinates
with the exceptional real direction horizontal. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f g : Coeff} {M : Matrix2}

def frame (f : Coeff) := Classical.epsilon (Frame f)
def angular (f : Coeff) := change (frame f) 0 f

theorem Frame.eq (h : Frame f M) : frame f = M :=
  Frame.unique (Classical.epsilon_spec ⟨M,h⟩) h

theorem frame_spec (hf : f ∈ U) (ht : angularTag f = 3) (hl : leadingTag f ≠ -2) :
    Frame f (frame f) := Classical.epsilon_spec (select_frame hf ht hl)

theorem odd_open : IsOpen {f | Distinguished f} := by
  have hr : Continuous R := continuous_iff_continuousAt.mpr (fun _ =>
    change_contAt continuousAt_const continuousAt_const continuousAt_id stable_right.direct.ne')
  have hl : Continuous L := continuous_iff_continuousAt.mpr (fun _ =>
    change_contAt continuousAt_const continuousAt_const continuousAt_id stable_left.direct.ne')
  have hc : Continuous (fun f : Coeff => f 3) := continuous_apply _
  exact (isOpen_lt (hc.mul (hc.comp hr)) continuous_const).inter
    (isOpen_lt (hc.mul (hc.comp hl)) continuous_const)

theorem frame_contAt (hf : f ∈ U) (ht : angularTag f = 3) (hl : leadingTag f ≠ -2) :
    ContinuousAt frame f := by
  change (if 0 < delta f then 3 else 1) = (3:ℕ) at ht
  have hd : 0 < delta f := by split at ht <;> first | assumption | omega
  have hsig : ∀ᶠ g in 𝓝 f, sigma g = -1 := by
    filter_upwards [continuous_delta.continuousAt.eventually (lt_mem_nhds hd)] with g hg
    have htag : angularTag g = 3 := by
      change (if 0 < delta g then 3 else 1) = (3:ℕ); rw [ite_eq_left hg]
    simp [sigma,htag]
  obtain ⟨N,hN,he⟩ := local_normalizer hf
  have ha : ∀ᶠ g in 𝓝 f, 0 < determinant (N g) ∧ AngularNormal (-1) (change (N g) 0 g) := by
    filter_upwards [he,hsig] with g hg hs; rwa [hs] at hg
  obtain ⟨hn,hg⟩ := ha.self_of_nhds
  obtain ⟨S,hs,hS⟩ := choose_rotation hg ((change_U hn.ne' f).2 hf)
    (by rw [←(linear_regular_tag hf hn 0).2]; exact hl)
  let A := fun g => compose S (N g)
  have hA : ContinuousAt A f := by unfold A compose act; fun_prop
  have hn' : 0 < determinant (A f) := by unfold A; rw [det_comp]; exact mul_pos hs.direct hn
  have hh := change_contAt (v:=fun _ => 0) hA continuousAt_const continuousAt_id hn'.ne'
  rw [change_linear_comp hn.ne' hs.direct.ne'] at hS
  have heq : frame =ᶠ[𝓝 f] A := by
    filter_upwards [ha,hh.eventually (odd_open.mem_nhds hS)] with g hg hG
    apply Frame.eq
    refine ⟨by unfold A; rw [det_comp]; exact mul_pos hs.direct hg.1,?_,hG⟩
    unfold A; rw [←change_linear_comp hg.1.ne' hs.direct.ne']
    exact hs.pushed (change_spec _ _ _ hs.direct.ne') hg.2
  exact hA.congr_of_eventuallyEq heq

theorem angular_contAt (hf : f ∈ U) (ht : angularTag f = 3) (hl : leadingTag f ≠ -2) :
    ContinuousAt angular f :=
  change_contAt (frame_contAt hf ht hl) continuousAt_const continuousAt_id
    (frame_spec hf ht hl).direct.ne'

end Chambers.Chart

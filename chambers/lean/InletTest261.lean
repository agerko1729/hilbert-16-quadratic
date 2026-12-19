import InletBands261

/-! Exclude a loop at the moving unoccupied focus by a radial bias. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
open Spoke (Gone)
variable {n:Plane}
theorem Double.away (h : Double f) (hn : n≠0) : Gone f n := by
  obtain ⟨a,ha⟩ := Zeros.branch_exists h.rotor.base h.det.ne'
  let F := fun z : Coeff => change Id2 (-a z) z
  have hc : ContinuousAt F f := change_contAt continuousAt_const ha.continuous.neg continuousAt_id id_pos.ne'
  have he : F f=f := by unfold F;rw [ha.start,neg_zero,change_id]
  have hi := hc.tendsto
  rw [he] at hi
  have ht := ha.continuous.eventually_ne (show a f≠n by rw [ha.start];exact hn.symm)
  filter_upwards [ha.solves,hi.eventually h.near,ht] with k hk hD hv hAt
  have hp := change_spec Id2 (-a k) k id_pos.ne'
  have he := hp.forward (a k)
  change vel k (a k)=0 at hk
  rw [act_id,add_neg_cancel,hk,act_zero] at he
  have hn := (hD he).same (hAt.push hp)
  rw [act_id,←sub_eq_add_neg,sub_eq_zero] at hn
  exact hv hn.symm

namespace Double
variable (h : Double f)
include h
theorem nocircuit : ¬circuit f := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨p,K,hz,hf,hk,hh⟩ := anchored_network (N.interior h.inf (by rw [h.lead];norm_num))
    h.simple h.inf h.rotor.base h.det
  by_cases he : p=0
  · rw [he] at hk
    exact h.no_network (hk.guard h.rotor h.det) hh
  exact (h.away he).safe h.simple h.inf hz hf _ hk hh

theorem regular (hu : Generic f) : f∈U := by
  apply (regular_iff f).mpr
  rintro (he|he|he|he)
  · exact h.good he
  · exact h.inf he
  · exact h.no_neutral hu he
  exact h.nocircuit he

theorem tested : Tested f := ⟨h.good,h.inf,h.nocircuit,h.regular⟩
theorem traced : Traced f := h.near.mono fun _ hg hk => (hg hk.1).tested
theorem count (hf : f∈U) : sizes f 0=(2,2) := by
  obtain ⟨I,J,hI,_,hJ,_,hn⟩ := h.pair
  have hk := h.precisely (nonneutral hf) (h.signed.ceiling hf h.rotor.base h.trace) hI hJ hn
  have hv : (field f).cycles=(field f).nest 0 := by
    ext G
    exact ⟨fun hg => ⟨hg,(field_eval _ _).trans h.rotor.base,h.surrounds _ hg.1⟩,fun hg => hg.1⟩
  unfold sizes
  rw [hv,hk,encard_pair hn]
end Double

end Chambers.Sct.Inlet

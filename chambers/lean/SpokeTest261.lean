import SpokeAbsent261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Spoke
open Chambers.Affine Wheel Node.Elliptic
variable {f : Coeff} {n : Plane}
theorem Gone.safe (h : Gone f n) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (hz : vel f n=0) (hf : Node.Focus (jac f n)) : Safe f n := by
  let M := standard f n
  have ha := hf.sign (show ((1,0):Plane)≠0 by simp)
  have h₁ : 0<determinant M*(jac f n).1.2 := by
    rw [show determinant M=(jac f n).1.2 from determinant_standard _ _]
    simpa [act,wedge] using ha
  have hv := left_ne_zero_of_mul h₁.ne'
  let u := -act M n
  have hp := change_spec M u f hv
  have he : act M n+u=0 := add_neg_cancel _
  have hh := h.transfer (u:=u) hv
  rw [he] at hh
  have hj := (hp.eigenvalues n).2
  rw [he] at hj
  apply Safe.pull hp
  rw [he]
  exact fun _ hk _ => hh.empty (rotor_push hz hf hp he h₁) (hj.symm ▸ focus_index hf)
    (simple_push hp hs) (mt hp.inverse.infinity hi) _ hk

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

theorem regular (hu : Usable f) : f∈U := by
  apply (regular_iff f).mpr
  rintro (he|he|he|he)
  · exact h.good he
  · exact h.inf he
  · exact h.no_neutral hu he
  exact h.nocircuit he

theorem tested : Tested f := ⟨h.good,h.inf,h.lead,h.unique,h.nocircuit,h.regular⟩
theorem traced : Traced f := h.near.mono fun _ hg hk => (hg hk.1).tested
theorem count (hf : f∈U) : sizes f 0=(2,2) := by
  obtain ⟨I,J,hI,_,hJ,_,hn⟩ := h.pair
  have hk := h.precisely (nonneutral hf) (ceiling hf h.unique h.lead 0) hI hJ hn
  have hv : (field f).cycles=(field f).nest 0 := by
    ext G
    exact ⟨fun hg => ⟨hg,(field_eval _ _).trans h.rotor.base,h.surrounds _ hg.1⟩,fun hg => hg.1⟩
  unfold sizes
  rw [hv,hk,encard_pair hn]
end Double
end Chambers.Spoke
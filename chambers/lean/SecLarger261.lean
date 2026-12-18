import SecWindow261
import SecDoubleGerm261

/-! A third alternating shell is impossible even for
exceptional coefficients. The two inner traps survive
small perturbations, as does the third outer shell. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Node.Elliptic
variable {f g k n : Coeff} {G K H S : Set Plane} {p : Plane}

namespace Guard
variable (h : Guard g K) (hr : Rotor f)
include h hr

theorem forward_shell (b : Guard k H) (he : Enters f g K) (hp : RadialPull f K) (hi : Exits f k H)
    (hf : (zeros f).Finite) {q : Plane} (hm : q ∈ inner K) (ho : q ∉ inner H) (ha : 0 < spin f q) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ inner K ∧ G ⊆ (inner H)ᶜ ∧ FourCycles.Surrounds G 0 := by
  let S := (closure (inner K) ∩ (inner H)ᶜ) ∩ {p | 0 ≤ spin f p}
  have hs : Box f S := ⟨hr,(h.compact_inner.inter_right (inner_open b.finiteSize.isClosed).isClosed_compl).inter_right
    (isClosed_le continuous_const (spin_cont f)),fun _ hx he =>
      hx.1.2 ((hp.sole hx.1.1 he).symm ▸ b.origin),fun _ h => h.2⟩
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have hh : affine (z 0)=q := by rw [hz,affine_up]
  have hn : compact f (z 0) ≠ 0 := fun he => spin_move ha (hh ▸ (finite_zero hw.ne' he).2)
  have hT := hz'.trajectory hn
  have hk (t : ℝ) (ht : 0≤t) := subset_closure (h.run_enter hr hT he hw (hh.symm ▸ hm) ht)
  have hu (t : ℝ) (ht : 0≤t) : affine (z t) ∈ S := by
    refine ⟨⟨hk t ht,fun he => ho ?_⟩,(hp.speed hr hT hw (hh.symm ▸ ha) hk ht).le⟩
    rw [←hh]
    exact b.run_exit hr hT hi (hT.height_pos hw t) he ht
  obtain ⟨G,hg,hG⟩ := hs.forward hf hT hw ((eventually_ge_atTop 0).mono hu)
  exact ⟨G,hg,h.entered hr he hg (fun _ hx => (hG hx).1.1),fun _ hx => (hG hx).1.2,h.center (fun _ hx => (hG hx).1.1) hg
    fun _ ht => hp.sole (subset_closure ht)⟩

end Guard

theorem Bands.no_larger (b : Bands f g k K H) (h : DoubleTrap f)
    (hn : Guard n S) (he : Enters f n S) (hp : RadialPull f S)
    (hin : p∈inner S) (hout : p∉inner K) (hs : 0<spin f p) : False := by
  have hc : Continuous (fun f => spin f p) := by unfold spin vel hom wedge;fun_prop
  have hm := h.near.and ((b.near h.rotor).and ((he.near hn).and
    ((hp.near hn h.rotor).and (hc.continuousAt.eventually_const_lt hs))))
  have hv : Tendsto (tilt f) (𝓝 (0:Plane)) (𝓝 f) := by simpa only [tilt_base] using (tilt_cont f).tendsto 0
  obtain ⟨v,hu,hh,hb,he,hp,hs⟩ := ((tilt_dense h.inf h.lead h.unique).and_eventually (hv.eventually hm)).exists
  have hz := (h.rotor.tilted v).base
  have hh := hh hz
  have hb := hb hz
  obtain ⟨G,hg,_,hi,_⟩ := hn.forward_shell hh.rotor hb.big he (hp hz) hb.out.exits hh.finite hin hout hs
  exact hh.no_exterior hb hu hg hi

end Chambers.Wheel

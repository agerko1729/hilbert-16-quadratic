import EllipticStrong261
import Forced261

/-! The strict entering condition forces a periodic orbit in
all sufficiently nearby fields with the same marked center. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane}

theorem Rotor.near (h : Rotor f) : ∀ᶠ g in 𝓝 f, vel g 0=0 → Rotor g := by
  have hs : 0 < (jac f 0).1.2 := by simpa [initial,act,wedge] using h.rot (1,0) (by simp)
  have he : tr f 0 ^2 < 4*det f 0 := by
    by_contra! hn
    obtain ⟨v,hv,he⟩ := Collar.eigen hn
    exact (h.rot _ hv).ne' he
  have hc : Continuous (fun g => (jac g 0).1.2) := by unfold jac;fun_prop
  have ht : Continuous (fun g => tr g 0 ^2) := by unfold tr;fun_prop
  have hd : Continuous (fun g => 4*det g 0) := by unfold det;fun_prop
  filter_upwards [hc.continuousAt.eventually_const_lt hs,ht.continuousAt.eventually_lt hd.continuousAt he]
    with g hs hh hg
  have hf : Node.Focus (jac g 0) := by rwa [Node.Focus,trace_jac,determinant_jac]
  exact ⟨hg,fun _ hp => pos_of_mul_pos_right (hf.sign hp) hs.le⟩

theorem Turns.forced (h : Turns f g) (hf : Guard f K) (he : RegularRim f K)
    (hr : Rotor g) (ht : 0<tr g 0) (hd : 0<det g 0)
    (hs : SimpleZeros g) (hl : LeadingRegular g) : Tests.Forced g 0 := by
  have h₁ : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
  have h₂ : Continuous (fun g => det g 0) := by unfold det;fun_prop
  filter_upwards [h.near hf he hr,hr.near,Zeros.leading_persists hl,Zeros.simple_persists hl hs,
    h₁.continuousAt.eventually_const_lt ht,h₂.continuousAt.eventually_const_lt hd] with G hh hg hl hs ht hd hz
  obtain ⟨Q,hQ,_,hsub⟩ := hf.pull_orbit (hg hz) (hh hz).1 (hh hz).2 ht hd (Zeros.finite hl.1 hs)
  exact ⟨Q,hQ,hsub⟩

end Chambers.Wheel

namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f : Coeff} {a b t : ℝ}

theorem Launch.forced (h : Launch a b f) (ht : t ∈ Ioo 0 (reachTime a b f)) :
    Tests.Forced (F a b f t) 0 := by
  obtain ⟨K,hK,_,h₀⟩ := h.occupied
  exact (turn h.definite ht.1).forced (periodic_guard h.rotor h.source.2.1 hK.1 h₀)
    (RegularRim.of_orbit hK.1) (h.rotates ⟨ht.1.le,ht.2.le⟩)
    (h.lower ht.2).2.2.1 (h.determinant_pos _) (h.simple _)
    ((infinity_regular_iff _).mp (h.infinity _).1).1

theorem Launch.robust (h : Launch a b f) (ht : t ∈ Ioo 0 (reachTime a b f)) :
    Tests.Robust (F a b f t) 0 := by
  refine (h.forced ht).robust (h.lower ht.2).goodFinite (h.infinity _).1 (h.no_circuit ⟨ht.1,ht.2.le⟩) ?_
  intro G hG
  obtain ⟨m,⟨hm,hd⟩,hs,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_eval] at hm
  rw [field_det] at hd
  have he : m=0 := by by_contra hn;nlinarith only [h.others t m hm hn,hd,sq_nonneg ((field (F a b f t)).trace m)]
  rwa [he] at hs

end Chambers.Node.Elliptic

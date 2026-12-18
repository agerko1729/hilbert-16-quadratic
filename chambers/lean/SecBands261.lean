import SecCeiling261
import SecOuter261
import RadialNoPair261

/-! An open pair of strict barriers forces two periodic
images. They exhaust the periodic images in generic charts. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Node.Elliptic
variable {f g k : Coeff} {K H G J : Set Plane} {p : Plane}

theorem inner_scale (hp : p∈inner K) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : t • p∈inner K := by
  intro r hr
  rw [smul_smul]
  exact hp (r*t) ⟨mul_nonneg hr.1 ht.1,(mul_le_of_le_one_left ht.1 hr.2).trans ht.2⟩

structure Bands (f g k : Coeff) (K H : Set Plane) : Prop where
  big : Guard g K
  small : Guard k H
  out : Beyond f g K
  push : RadialPush f K
  inc : Enters f k H
  pull : RadialPull f H
  point : ∃ p∈H, p∈inner K ∧ 0<spin f p

namespace Bands
variable (h : Bands f g k K H)
include h

theorem near (hr : Rotor f) : ∀ᶠ F in 𝓝 f, vel F 0=0 → Bands F g k K H := by
  obtain ⟨p,hp,hm,ht⟩ := h.point
  have hc : Continuous (fun f => spin f p) := by unfold spin vel hom wedge;fun_prop
  filter_upwards [h.out.near h.big,h.push.near h.big hr,h.inc.near h.small,h.pull.near h.small hr,
    hc.continuousAt.eventually_const_lt ht] with F ha hb hc hd hp' hz
  exact ⟨h.big,h.small,ha,hb hz,hc,hd hz,⟨p,hp,hm,hp'⟩⟩

theorem forces (hr : Rotor f) (hd : 0<det f 0) (ht : 0<tr f 0) (hf : (zeros f).Finite) :
    ∃ G J, (field f).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 ∧ G⊆inner H ∧
      (field f).PeriodicOrbit J ∧ FourCycles.Surrounds J 0 ∧ J⊆inner K ∧ G≠J := by
  obtain ⟨p,hp,hm,hs⟩ := h.point
  obtain ⟨G,hG,hsub,h₀⟩ := h.small.pull_orbit hr h.inc h.pull ht hd hf
  obtain ⟨J,hJ,hsub',hout,h₁⟩ := h.big.push_shell hr h.small h.out.exits h.push h.inc hf hm
    (fun e => inner_ne e hp) hs
  refine ⟨G,J,hG,h₀,hsub,hJ,h₁,hsub',fun he => ?_⟩
  rw [←he] at hout
  obtain ⟨z,_,_,_,rfl⟩ := hG
  exact hout (mem_range_self 0) (hsub (mem_range_self 0))

theorem outside (hr : Rotor f) (hd : 0<det f 0) (hg : (field f).PeriodicOrbit G)
    (hs : FourCycles.Surrounds G 0) (hi : G⊆inner H) : ¬G⊆(inner K)ᶜ := by
  intro hn
  obtain ⟨p,hp,hm,_⟩ := h.point
  obtain ⟨r,hr,hv⟩ := (periodic_guard hr hd hg hs).point (h.small.nonzero hp)
  exact hn hv.1 (inner_scale hm ⟨hr.le,(inner_lt hp (hi hv.1)).le⟩)

end Bands
end Chambers.Wheel

namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f : Coeff} {G J : Set Plane}

theorem Usable.two_clean (h : Usable f) (hs : Sole f) (ht : tr f 0≠0)
    (hG : (field f).PeriodicOrbit G) (hJ : (field f).PeriodicOrbit J) (hne : G≠J) : ¬neutral f := by
  have hb : Tests.Robust f 0 := by
    intro R _ _ hh
    exact (hne ((hh _ hG (hs.surrounds _ hG)).symm.trans (hh _ hJ (hs.surrounds _ hJ)))).elim
  obtain ⟨A,u,g,_,hp,hg,hq,hd,hp',hj,hm⟩ := h
  have hpolar : 1+2*g 3≠0 := by intro he;apply hp';linarith only [he]
  have hz : vel g (act A 0+u)=0 := by rw [hp.forward,hs.1,act_zero]
  have ht' := (hp.eigenvalues 0).1.trans_ne ht
  have hh := Tests.rect_clean hg hq hd hj hpolar hm hz ht' (hb.push hp)
  exact (Tests.Clean.unpush hp hh).no_neutral hs.surrounds

theorem Sole.pair (h : Sole f) (he : ¬neutral f) (ht : Tests.Ceiling (field f) 0)
    (hG : (field f).PeriodicOrbit G) (hJ : (field f).PeriodicOrbit J) (hne : G≠J) :
    (field f).nest 0={G,J} := by
  have hm (G) (hg : (field f).PeriodicOrbit G) : G∈(field f).nest 0 :=
    ⟨Return.orbit_isolated he hg,(field_eval _ _).trans h.1,h.surrounds _ hg⟩
  have hs : {G,J}⊆(field f).nest 0 := pair_subset (hm _ hG) (hm _ hJ)
  symm;apply (toFinite ({G,J}:Set (Set Plane))).eq_of_subset_of_encard_le hs
  rw [encard_pair hne];exact ht

end Chambers.Node.Elliptic

import SecBands261
import ShiftForce261

/-! The intersection with a positive horizontal ray
persists in any prescribed open interval. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Node.Elliptic
variable {f : Coeff} {K H : Set Plane} {r s : ℝ}

def peg (r : ℝ) : Plane := (r,0)

theorem peg_scale (r s : ℝ) : r • peg s=peg (r*s) := by simp [peg]
theorem peg_lt (hp : peg r∈rim K) (hs : 0<s) (hr : s<r) : peg s∈inner K := by
  have ht := rim_inner hp ⟨(div_pos hs (hs.trans hr)).le,(div_lt_one (hs.trans hr)).mpr hr⟩
  rwa [peg_scale,div_mul_cancel₀ _ (hs.trans hr).ne'] at ht

theorem peg_unique (hr : 0<r) (hs : 0<s) (hp : peg r∈rim K) (hq : peg s∈rim K) : r=s := by
  rcases lt_trichotomy r s with he|he|he
  · exact (inner_ne (peg_lt hq hr he) hp.1).elim
  · exact he
  exact (inner_ne (peg_lt hp hs he) hq.1).elim

theorem Guard.peg (h : Guard f K) : ∃ r> (0:ℝ), Wheel.peg r ∈ rim K := by
  obtain ⟨r,hr,hp⟩ := h.point (show Wheel.peg 1≠0 by simp [Wheel.peg])
  rw [peg_scale,mul_one] at hp
  exact ⟨r,hr,hp⟩

theorem Guard.window (h : Guard f K) (hp : (field f).PeriodicOrbit K)
    (hk : (field f).hyperbolic K) (hr : 0<r) (hm : Wheel.peg r∈rim K)
    {I : Set ℝ} (hi : IsOpen I) (he : r∈I) :
    ∀ᶠ g in 𝓝 f, Sole g → Rotor g →
      ∃ s∈I, 0<s ∧ ∃ G, (field g).PeriodicOrbit G ∧ Guard g G ∧ Wheel.peg s∈rim G := by
  let S := {p : Plane | p.2≠0 ∨ p.1<0 ∨ p.1∈I}
  have ho : IsOpen S := (isOpen_ne_fun continuous_snd continuous_const).union
    ((isOpen_lt continuous_fst continuous_const).union (hi.preimage continuous_fst))
  have hs : K⊆S := by
    intro p hx
    by_cases hy : p.2=0
    swap;exact .inl hy
    rcases lt_or_ge p.1 0 with ha|ha
    · exact .inr (.inl ha)
    have hv : 0<p.1 := ha.lt_of_ne (fun hh => h.nonzero hx (Prod.ext hh.symm hy))
    have hz : Wheel.peg p.1=p := Prod.ext rfl hy.symm
    have ht := peg_unique hv hr (hz.symm ▸ h.orbit_rim hp hx) hm
    exact .inr (.inr (ht.symm ▸ he))
  obtain ⟨_,_,_,hh⟩ := Capture.uniform hk hp ho hs
  filter_upwards [(physical_params.tendsto f).eventually hh] with g hg hS hR
  simp only [FourCycles.Flow.field_coefficients] at hg
  obtain ⟨G,hG,_,hx,_⟩ := hg
  have hB := periodic_guard hR hS.2.1 hG.1 (hS.surrounds _ hG.1)
  obtain ⟨s,hs,hr⟩ := hB.peg
  have he : s∈I := ((hx hr.1).resolve_left fun he => he rfl).resolve_left hs.not_gt
  exact ⟨s,he,hs,G,hG.1,hB,hr⟩

end Chambers.Wheel

import SkiesMiddleBody261

/-! Interleaved barriers from two isolated periodic images.
A full regular neighborhood is unnecessary when both
images are hyperbolic and the active mark is known. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane} {r : ℝ}
theorem Guard.window_covered (h : Guard f K) (hp : (field f).PeriodicOrbit K)
    (hk : (field f).hyperbolic K) (hr : 0<r) (hm : Wheel.peg r∈rim K)
    {I : Set ℝ} (hi : IsOpen I) (he : r∈I) :
    ∀ᶠ g in 𝓝 f, Skies.Median.Enclosed g 0 → 0<det g 0 → Rotor g →
      ∃ s∈I, 0<s ∧ ∃ G, (field g).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 ∧ Wheel.peg s∈rim G := by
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
  filter_upwards [(physical_params.tendsto f).eventually hh] with g hg hS hD hR
  simp only [FourCycles.Flow.field_coefficients] at hg
  obtain ⟨G,hG,_,hx,_⟩ := hg
  have hu := hS _ hG.1
  have hB := periodic_guard hR hD hG.1 hu
  obtain ⟨s,hs,hr⟩ := hB.peg
  have he : s∈I := ((hx hr.1).resolve_left fun he => he rfl).resolve_left hs.not_gt
  exact ⟨s,he,hs,G,hG.1,hu,hr⟩


theorem Out.beyond {g : Coeff} (ho : Out g f K) (hg : Guard f K) (hr : RegularRim f K) :
    Beyond g f K := by
  intro p hp
  obtain ⟨r,hr',he⟩ := ho _ (Guard.rim_closure hp)
  have hv := (hg.moving hp).resolve_right (hr _ hp)
  rw [he,show wedge (vel f p+r • p) (vel f p)=r*Wheel.spin f p by simp [wedge,Wheel.spin];ring]
  exact mul_pos hr' hv
end Chambers.Wheel

namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine

def Localized (f : Coeff) := ∀ᶠ d in 𝓝 (0:ℝ),Body (bias f d)
def Covered (f : Coeff) := ∃g k K H,Bands f g k K H
variable {f g : Coeff} {w : Data} {K H : Set Plane} {r s : ℝ}
theorem localized (h : w.Roots) (hu : 0<test w) (hf : Turns w) (ht : 0<tr w.f w.q) : Localized (core w) := by
  have hh : Tendsto (bias (core w)) (𝓝 0) (𝓝 (core w)) := by
    simpa only [bias_zero] using (bias_cont (core w)).tendsto 0
  exact (hh.eventually (body_near h hu hf ht)).mono fun d hd=>hd ((normal h).biased d)
theorem Localized.self (h : Localized f) : Body f := by simpa [bias_zero] using h.self_of_nhds
theorem Localized.pos (h : Localized f) : ∀ᶠ d in 𝓝[>] (0:ℝ),Body (bias f d) := h.filter_mono nhdsWithin_le_nhds
theorem Localized.neg (h : Localized f) : ∀ᶠ d in 𝓝[>] (0:ℝ),Body (bias f (-d)) := by
  have he : Tendsto (fun d:ℝ=>-d) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  exact he.eventually h

theorem Localized.ordered (hl : Localized f) (hn : ¬neutral f)
    (hK : (field f).PeriodicOrbit K) (hH : (field f).PeriodicOrbit H)
    (hr : 0<r) (hs : 0<s) (hp : peg r∈rim K) (hq : peg s∈rim H) (ht : s<r) : Covered f := by
  have h := hl.self
  have hk := periodic_guard h.rotor h.positive hK (h.enc _ hK)
  have hh := periodic_guard h.rotor h.positive hH (h.enc _ hH)
  obtain ⟨m,hm,hm'⟩ := exists_between ht
  have ha := hk.window_covered hK (Return.orbit_hyperbolic hn hK) hr hp isOpen_Ioi hm'
  have hb := hh.window_covered hH (Return.orbit_hyperbolic hn hH) hs hq isOpen_Iio hm
  have he := (bias_limit f (-1)).eventually ha
  have he' := (bias_limit f 1).eventually hb
  simp only [one_mul,neg_one_mul] at he he'
  obtain ⟨d,hd,hx,hy,he,he'⟩ := (eventually_mem_nhdsWithin.and (hl.neg.and (hl.pos.and (he.and he')))).exists
  change 0<d at hd
  obtain ⟨x,hx',hx₀,X,hX,hsX,hxX⟩ := he hx.enc hx.positive hx.rotor
  obtain ⟨y,hy',hy₀,Y,hY,hsY,hyY⟩ := he' hy.enc hy.positive hy.rotor
  have h₁ := periodic_guard hx.rotor hx.positive hX hsX
  have h₂ := periodic_guard hy.rotor hy.positive hY hsY
  have ha : Out f (bias f (-d)) X := by
    intro p _;exact ⟨d,hd,by rw [bias_vel];module⟩
  have hb : Out (bias f d) f Y := by
    intro p _;exact ⟨d,hd,bias_vel _ _ _⟩
  have hv : 0<spin f (peg y) := by
    rw [←bias_spin f d]
    exact (h₂.moving hyY).resolve_right (RegularRim.of_orbit hY _ hyY)
  exact ⟨_,_,_,_,h₁,h₂,ha.beyond h₁ (RegularRim.of_orbit hX),ha.push h₁,
    hb.enters h₂ (RegularRim.of_orbit hY),hb.pull h₂ (RegularRim.of_orbit hY),
    _,hyY.1,peg_lt hxX hy₀ (lt_trans hy' hx'),hv⟩
theorem Localized.covered (h : Localized f) (hp : Spoke.Pair f 0) : Covered f := by
  have hb := h.self
  have hn := hb.no_neutral hp
  obtain ⟨I,J,hI,hi,hJ,hj,hne⟩ := hp
  obtain ⟨r,hr,hr'⟩ := (periodic_guard hb.rotor hb.positive hI hi).peg
  obtain ⟨s,hs,hs'⟩ := (periodic_guard hb.rotor hb.positive hJ hj).peg
  rcases lt_trichotomy s r with he|rfl|he
  · exact h.ordered hn hI hJ hr hs hr' hs' he
  · exact (hne (hI.eq_of_mem hJ hr'.1 hs'.1)).elim
  exact h.ordered hn hJ hI hs hr hs' hr' he
end Chambers.Skies.Median
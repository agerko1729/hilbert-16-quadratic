import SkiesMiddleSafe261

/-! Detunings of a simple weak focus exclude exterior candidates
if every small detuning toward its birth has at most one period. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane}
theorem Guard.sink_wall (h : Guard f K) (hl : LeadingRegular f)
    (hs : SimpleZeros f) (hd : 0<det f 0) (ht : tr f 0=0)
    (hp : 0<Hopf.first f 0) (hu : ∀ᶠ d in 𝓝[>] (0:ℝ),noPair (bias f (-d))) : False := by
  apply h.contradiction ht.le
  · have he := nearby hl hs hd
    filter_upwards [hu,(bias_limit f (-1)).eventually he,(bias_limit f (-2)).eventually he] with t ht hg hh
    rw [neg_one_mul] at hg
    exact ⟨ht,hg.1,hg.2,hh.2⟩
  apply Eventually.frequently
  filter_upwards [weak_birth h.base ht hd (t:= -2) (by linarith)
    ((inner_open h.finiteSize.isClosed).mem_nhds h.origin)] with d hd
  obtain ⟨G,hg,he⟩ := hd
  exact ⟨G,hg.1.1.1,he⟩

theorem Guard.source_wall (h : Guard f K) (hl : LeadingRegular f)
    (hs : SimpleZeros f) (hd : 0<det f 0) (ht : tr f 0=0)
    (hp : Hopf.first f 0<0) (hu : ∀ᶠ d in 𝓝[>] (0:ℝ),noPair (bias f d)) : False := by
  have hb : ∀ᶠ d in 𝓝[>] (0:ℝ), ∃G,(field (bias f (2*d))).PeriodicOrbit G ∧ G ⊆ inner K := by
    filter_upwards [weak_birth h.base ht hd (t:=2) (by linarith)
      ((inner_open h.finiteSize.isClosed).mem_nhds h.origin)] with d hd
    obtain ⟨G,hg,he⟩ := hd
    exact ⟨G,hg.1.1.1,he⟩
  have ht₁ := (bias_limit f 1).eventually ((nearby hl hs hd).and
    ((Zeros.leading_persists hl).and (Zeros.simple_persists hl hs)))
  have ht₂ := (bias_limit f 2).eventually (nearby hl hs hd)
  simp only [one_mul] at ht₁
  obtain ⟨d,⟨G,hG,hsub⟩,⟨⟨_,hv⟩,hl',hs'⟩,⟨_,hv'⟩,hu,hh⟩ :=
    (hb.and (ht₁.and (ht₂.and (hu.and self_mem_nhdsWithin)))).exists
  change 0<d at hh
  have ht' : 0<tr (bias f d) 0 := by rw [bias_tr];linarith only [hh,ht]
  have hm := (h.strict_inner (mul_pos (by norm_num : (0:ℝ)<2) hh).ne' hG (hsub.trans subset_closure)).2
  have hg := periodic_guard (h.toRotor.biased _) hv' hG hm
  have he := (two_tilt h hh hg (RegularRim.of_orbit hG) hsub ht' hv hl'.1 hs').self_of_nhds
  rw [tilt_base] at he
  exact he hu
end Chambers.Wheel

namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
variable {w : Data} {s:ℝ} (h : w.Roots)
include h
theorem out_weak (hu : 0<test w) (ht : tr w.f w.q=0) (he : 0<ell w ∨ ell w<0 ∧ tr w.f w.s<0)
    (K : Set Plane) (hK : Guard (core w) K) : False := by
  have hd := h.marked.2.1.2.trans_eq (track h).2.symm
  have hs := simple_push (move h) h.regular_roots
  have hi := leading_of_good_infinity (mt (move h).inverse.infinity h.chart.infty.1)
  have hz := (track h).1.trans ht
  have hh := core_near h hu
  obtain ⟨u,hp,hm⟩ := first_mul h ht
  rcases he with he|⟨he,hq⟩
  · apply hK.sink_wall hi hs hd hz (by rw [first_core h,hm];exact mul_pos hp he)
    filter_upwards [(bias_limit (core w) (-1)).eventually hh,self_mem_nhdsWithin] with d hd hx
    rw [neg_one_mul] at hd
    change 0<d at hx
    have hn := (normal h).biased (-d)
    exact unique_of_signed hn.zero ((hd hn).sink (by rw [bias_tr,hz];linarith only [hx]))
  apply hK.source_wall hi hs hd hz (by rw [first_core h,hm];exact mul_neg_of_pos_of_neg hp he)
  filter_upwards [(bias_limit (core w) 1).eventually hh,self_mem_nhdsWithin] with d hd hx
  rw [one_mul] at hd
  change 0<d at hx
  have hn := (normal h).biased d
  exact unique_of_signed hn.zero ((hd hn).source hq (by rw [bias_tr,hz];linarith only [hx]))

theorem weak_turns (ht : tr w.f w.q=0) : Turns w := by
  unfold Turns;rw [ht];linarith only [h.marked.2.1.2]
theorem weak_vacant (hu : 0<test w) (ht : tr w.f w.q=0) (he : 0<ell w ∨ ell w<0 ∧ tr w.f w.s<0)
    (G : Set Plane) (hG : (field w.f).PeriodicOrbit G) : False := by
  have hf := weak_turns h ht
  have hg := (show Binest.Circle _ _ _ from ⟨hG,wraps h hf G hG,h.zn.2.1⟩).push (move h)
  rw [act_id,add_neg_cancel] at hg
  exact out_weak h hu ht he _ (periodic_guard (core_rotor h hf)
    (h.marked.2.1.2.trans_eq (track h).2.symm) hg.orbit hg.around)
end Chambers.Skies.Median
import SpokeShear261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Spoke
open Chambers.Affine Wheel
variable {g f : Coeff} {K : Set Plane} {s t : ℝ}
def edge (s : ℝ) (K : Set Plane) := slip s '' K
theorem iso (s : ℝ) (g : Coeff) : ((push s g).conjugacy.map : Plane→Plane)=slip s := by
  funext p;change act (matrix s) p+0=slip s p;rw [forward,add_zero]
@[simp] theorem slipped (s : ℝ) (p : Plane) : slip s (slip (-s) p)=p := by
  simpa only [neg_neg] using unslip (-s) p
@[simp] theorem slideBase (s : ℝ) : slip s 0=0 := by simp [slip]
theorem slip_smul (s t : ℝ) (z : Plane) : slip s (t • z)=t • slip s z := by
  ext <;> simp [slip]
  ring
theorem fixed (s : ℝ) (h : vel f 0=0) : vel (swung s f) 0=0 := by
  simpa only [h,slideBase] using motion s f 0
theorem inside (s : ℝ) (K : Set Plane) : MapsTo (slip (-s)) (closure (inner (edge s K))) (closure (inner K)) := by
  have hu : MapsTo (slip (-s)) (inner (edge s K)) (inner K) := by
    intro p hp t ht he
    apply hp t ht
    exact ⟨_,he,by rw [slip_smul,slipped]⟩
  apply hu.closure
  unfold slip;fun_prop
def Wind (t : ℝ) (f : Coeff) (K : Set Plane) := ∀p∈closure (inner K),p≠0 → ∀ a:ℝ,vel f p=a • p → 0<t*a
theorem Wind.image (h : Wind t (swung (-s) f) K) : Wind t f (edge s K) := by
  intro z hz hn a he
  have hh : slip (-s) z≠0 := fun e => hn (by rw [←slipped s z,e,slideBase])
  apply h _ (inside s K hz) hh
  rw [motion,he,slip_smul]
theorem Wind.near (h : Wind t f K) (hg : Guard g K) (hf : Rotor f) (ht : t≠0) :
    ∀ᶠ F in 𝓝 f,vel F 0=0 → Wind t F K := by
  rcases lt_or_gt_of_ne ht with ht|ht
  · have hp : RadialPull f K := fun p hp hn a he => neg_of_mul_pos_right (h p hp hn a he) ht.le
    filter_upwards [hp.near hg hf] with F hF hz p hp hn a he
    exact mul_pos_of_neg_of_neg ht (hF hz p hp hn a he)
  have hp : RadialPush f K := fun p hp hn a he => pos_of_mul_pos_right (h p hp hn a he) ht.le
  filter_upwards [hp.near hg hf] with F hF hz p hp hn a he
  exact mul_pos ht (hF hz p hp hn a he)

theorem periodic (h : (field g).PeriodicOrbit K) (s : ℝ) : (field (swung s g)).PeriodicOrbit (edge s K) := by
  have he := (push s g).conjugacy.periodic h
  rwa [iso] at he
theorem holder (h : Guard g K) (hg : (field g).PeriodicOrbit K)
    (he : FourCycles.Surrounds K 0) (hd : 0<det g 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), Guard (swung s g) (edge s K) := by
  have hh := (continuous_swing g).tendsto 0
  rw [swing_zero] at hh
  filter_upwards [hh.eventually h.toRotor.near] with s hs
  have hv := (push s g).eigenvalues 0
  rw [act_zero,zero_add] at hv
  refine periodic_guard (hs (fixed s h.toRotor.base)) (hv.2.symm ▸ hd) (periodic hg s) ?_
  have he := FourCycles.Conjugacy.surrounds_map (push s g).conjugacy.map he
  rwa [iso,slideBase] at he
end Chambers.Spoke
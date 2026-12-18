import SitesDetect261
import SitesRank261

/-! A full splitting of a single clean weak focus leads to one
ambient marked path germ. The mark and all twelve coefficients
can vary. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open RootsChart Chambers.Affine
variable {f : Coeff} {p : Plane} {m : ℕ} {s : ℝ}

def side (s : ℝ) (m : ℕ) : Set Mark :=
  {w | Steps s 0 w ∧ w.1 ∈ U ∧ sizes w.1 w.2=(↑m,↑m)}

theorem Clean.forward (hc : Clean f p) (P : LyapOrder (field f) p (2*m)) :
    ∃ R > (0:ℝ), ∀ᶠ w in 𝓝 (f,p), Steps s 0 w →
      (m:ℕ∞) ≤ (localNest (field w.1) w.2 R).encard → w ∈ side s m := by
  obtain ⟨R,hR,hup⟩ := upper P (zeroTrace hc.trace hc.positive) hc.zero
  have hh := (good_infinity_persists hc.infinite).and
    (Limit.simple_no_circuit hc.simple hc.infinite hc.nocircuit)
  refine ⟨R,hR,?_⟩
  filter_upwards [hup,hc.capture hR,hc.near_finite,(continuous_fst.tendsto (f,p)).eventually hh]
    with w hu hcap hfinite hg he hlo
  obtain ⟨hinf,hci⟩ := hg
  have ha : (small w.1 w.2 R).encard ≤ (↑m:ℕ∞) := by
    simpa only [show 2*m/2 = m by omega] using hu he.1
  have hs : localNest (field w.1) w.2 R ⊆ small w.1 w.2 R :=
    fun _ h => ⟨h.1.1.1.1,h.2⟩
  have hsubs := (Set.finite_of_encard_le_coe ha).eq_of_subset_of_encard_le' hs (ha.trans hlo)
  have hors (G) (hp : (field w.1).PeriodicOrbit G) : G ∈ (field w.1).hyperbolicNest w.2 :=
    (hsubs.symm.subset (hcap _ hp)).1
  have hm : w.1 ∈ U := by
    apply (regular_iff _).mpr
    rintro (h|h|h|h)
    · exact hfinite he.1 (left_ne_zero_of_mul he.2.ne') h
    · exact hinf h
    · exact Capture.nonneutral_of_hyperbolic (fun _ h => (hors _ h).2) h
    · exact hci h
  have hk : (field w.1).cycles.encard ≤ (↑m:ℕ∞) :=
    (encard_mono (show (field w.1).cycles ⊆ small w.1 w.2 R from fun _ h => hcap _ h.1)).trans ha
  have hl : (↑m:ℕ∞) ≤ ((field w.1).nest w.2).encard :=
    hlo.trans (encard_mono (fun _ h => h.1.1))
  have hp : ((field w.1).nest w.2).encard ≤ (field w.1).cycles.encard :=
    encard_mono (fun _ h => h.1)
  exact ⟨he,hm,Prod.ext (le_antisymm hk (hl.trans hp)) (le_antisymm (hp.trans hk) hl)⟩

theorem Clean.back (hc : Clean f p) (R : ℝ) (hR : 0<R) :
    ∀ᶠ w in 𝓝 (f,p), w ∈ side s m → vel w.1 w.2=0 ∧ (m:ℕ∞) ≤ (small w.1 w.2 R).encard := by
  filter_upwards [hc.capture hR] with w hw hmem
  have he : (field w.1).cycles.encard=m := congrArg Prod.fst hmem.2.2
  exact ⟨hmem.1.1,he.symm.le.trans (encard_mono (fun _ h => hw _ h.1))⟩

theorem Clean.germ (hc : Clean f p) (ha : Steps s (m+1) (f,p))
    (hr : ∀ (H : Signed (field f) p) (B : Half H) (_P : LyapOrder (field f) p (2*(m+1))),
      Surjective (fderiv ℝ (diag B (m+1)) (f,p))) :
    PathGerm (side s (m+1)) (f,p) := by
  have hcl : (f,p) ∈ closure (side s (m+1)) := by
    refine mem_closure_iff_nhds.mpr (fun W hW => ?_)
    obtain ⟨w,hw,hv⟩ := ((hc.splitting ha).and_eventually hW).exists
    exact ⟨w,hv,hw⟩
  obtain ⟨hz,h,P,hs,_⟩ := ha
  obtain ⟨H⟩ := h.sectionFlow
  obtain ⟨B⟩ := FourCycles.Confinement.Hopf.build_half H h
  exact saturated_germ B h hz P hs (hr H B P) hcl (hc.forward P) hc.back

theorem Clean.one_germ (hc : Clean f p) (h₁ : first f p*s < 0) :
    PathGerm (side s 1) (f,p) :=
  hc.germ (m:=0) (steps_one hc.zero hc.trace hc.positive h₁)
    (fun _ B _ => rank_one B (zeroTrace hc.trace hc.positive) hc.zero)

theorem Clean.two_germ (hc : Clean f p) (h₁ : first f p=0) (h₂ : 0 < second f p*s) :
    PathGerm (side s 2) (f,p) :=
  hc.germ (m:=1) (quintic hc.zero hc.trace hc.positive h₁ h₂)
    (fun _ B P => rank_two B (zeroTrace hc.trace hc.positive) hc.zero P h₁ (left_ne_zero_of_mul h₂.ne'))

theorem Clean.three_germ (hc : Clean f p) (h₁ : first f p=0)
    (h₂ : second f p=0) (h₃ : third f p*s < 0) : PathGerm (side s 3) (f,p) :=
  hc.germ (m:=2) (septic hc.zero hc.trace hc.positive h₁ h₂ h₃)
    (fun _ B P => rank_three B (zeroTrace hc.trace hc.positive) hc.zero P h₁ h₂ (left_ne_zero_of_mul h₃.ne))

end Chambers.Hopf

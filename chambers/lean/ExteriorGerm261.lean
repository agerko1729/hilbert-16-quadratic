import WeakRetain261
import UnfoldGerm261

/-! The simultaneous splitting side with hyperbolic exterior cycles,
possibly at either mark. Both the total and the inner count are
prescribed, and the result applies to all neighboring fields. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open RootsChart Chambers.Affine
variable {f : Coeff} {p : Plane} {m : ℕ} {s : ℝ}

def sector (s : ℝ) (K : ℕ∞ × ℕ∞) : Set Mark :=
  {w | Steps s 0 w ∧ w.1 ∈ U ∧ sizes w.1 w.2=K}

def grown (s : ℝ) (m : ℕ) (f : Coeff) (p : Plane) := sector s (sizes f p + ((m:ℕ∞),(m:ℕ∞)))

theorem SimpleMark.forward (hc : SimpleMark f p) (P : LyapOrder (field f) p (2*m)) :
    ∃ R > (0:ℝ), ∀ᶠ w in 𝓝 (f,p), Steps s 0 w →
      (m:ℕ∞) ≤ (localNest (field w.1) w.2 R).encard → w ∈ grown s m f p := by
  obtain ⟨Q,hQ,hup⟩ := Chambers.Hopf.upper P (zeroTrace hc.trace hc.positive) hc.zero
  obtain ⟨L,hL,hlo⟩ := nest_more hc.hyperbolic p
  let R := min Q L
  have hR : 0<R := lt_min hQ hL
  refine ⟨R,hR,?_⟩
  filter_upwards [hup,hc.upper hR,hlo,hc.rest] with w hu hcap hmore hrest he hlo
  have ha : (small w.1 w.2 R).encard ≤ (↑m:ℕ∞) := by
    have hh := (encard_mono (small_mono w.1 w.2 (min_le_left Q L))).trans (hu he.1)
    simpa only [show 2*m/2=m by omega] using hh
  have hs : localNest (field w.1) w.2 R ⊆ small w.1 w.2 R := fun _ h => ⟨h.1.1.1.1,h.2⟩
  have hsubs := (Set.finite_of_encard_le_coe ha).eq_of_subset_of_encard_le' hs (ha.trans hlo)
  have hm := hcap.2 he.1 (left_ne_zero_of_mul he.2.ne')
    (fun _ h => (hsubs.symm.subset h).1.2)
  refine ⟨he,hm,?_⟩
  have hhi : (field w.1).cycles.encard ≤ (field f).cycles.encard + (m:ℕ∞) :=
    hcap.1.trans (add_le_add le_rfl ha)
  have hd : localNest (field w.1) w.2 R ⊆ localNest (field w.1) w.2 L :=
    fun _ h => ⟨h.1,h.2.trans (Metric.ball_subset_ball (min_le_right _ _))⟩
  have hlt : ((field f).nest p).encard + (m:ℕ∞) ≤ ((field w.1).nest w.2).encard :=
    (add_le_add le_rfl (hlo.trans (encard_mono hd))).trans (hmore he.1)
  have hrs := hrest he.1
  rw [←(cycles_finite f).cast_ncard_eq,←(cycles_finite w.1).cast_ncard_eq] at hhi
  rw [←(nest_finite f p).cast_ncard_eq,←(nest_finite w.1 _).cast_ncard_eq] at hlt
  have hh : (field w.1).cycles.ncard ≤ (field f).cycles.ncard + m := by exact_mod_cast hhi
  have hl : ((field f).nest p).ncard + m ≤ ((field w.1).nest w.2).ncard := by exact_mod_cast hlt
  apply Prod.ext
  · change (field w.1).cycles.encard=(field f).cycles.encard+↑m
    rw [←(cycles_finite f).cast_ncard_eq,←(cycles_finite w.1).cast_ncard_eq]
    exact_mod_cast (show (field w.1).cycles.ncard=(field f).cycles.ncard+m by omega)
  change ((field w.1).nest w.2).encard=((field f).nest p).encard+↑m
  rw [←(nest_finite f p).cast_ncard_eq,←(nest_finite w.1 _).cast_ncard_eq]
  exact_mod_cast (show ((field w.1).nest w.2).ncard=((field f).nest p).ncard+m by omega)

theorem SimpleMark.back (hc : SimpleMark f p) (R : ℝ) (hR : 0<R) :
    ∀ᶠ w in 𝓝 (f,p), w ∈ grown s m f p → vel w.1 w.2=0 ∧ (m:ℕ∞) ≤ (small w.1 w.2 R).encard := by
  filter_upwards [hc.upper hR] with w hw hmem
  have he : (field w.1).cycles.encard=(field f).cycles.encard+↑m := congrArg Prod.fst hmem.2.2
  have hh := hw.1
  rw [he,←(cycles_finite f).cast_ncard_eq] at hh
  refine ⟨hmem.1.1,?_⟩
  by_cases hfin : (small w.1 w.2 R).Finite
  · rw [←hfin.cast_ncard_eq] at hh ⊢
    have ht : (field f).cycles.ncard + m ≤ (field f).cycles.ncard + (small w.1 w.2 R).ncard := by
      exact_mod_cast hh
    exact_mod_cast (show m ≤ (small w.1 w.2 R).ncard by omega)
  rw [Set.Infinite.encard_eq hfin]
  exact le_top

theorem SimpleMark.born (hc : SimpleMark f p) (ha : Steps s (m+1) (f,p)) :
    (f,p) ∈ closure (grown s (m+1) f p) := by
  have hd := ha
  obtain ⟨_,_,P,_,_⟩ := hd
  obtain ⟨R,hR,hu⟩ := hc.forward (s:=s) P
  refine mem_closure_iff_nhds.mpr (fun W hW => ?_)
  obtain ⟨w,⟨he,hlo⟩,hw,hv⟩ := ((ha.splitting hR).and_eventually (hu.and hW)).exists
  exact ⟨w,hv,hw he hlo⟩

theorem SimpleMark.germ (hc : SimpleMark f p) (ha : Steps s (m+1) (f,p))
    (hr : ∀ (H : Signed (field f) p) (B : Half H) (_P : LyapOrder (field f) p (2*(m+1))),
      Surjective (fderiv ℝ (diag B (m+1)) (f,p))) :
    PathGerm (grown s (m+1) f p) (f,p) := by
  have hcl := hc.born ha
  obtain ⟨hz,h,P,hs,_⟩ := ha
  obtain ⟨H⟩ := h.sectionFlow
  obtain ⟨B⟩ := FourCycles.Confinement.Hopf.build_half H h
  exact saturated_germ B h hz P hs (hr H B P) hcl (hc.forward P) hc.back

theorem SimpleMark.one_germ (hc : SimpleMark f p) (h₁ : first f p*s < 0) :
    PathGerm (grown s 1 f p) (f,p) :=
  hc.germ (m:=0) (steps_one hc.zero hc.trace hc.positive h₁)
    (fun _ B _ => rank_one B (zeroTrace hc.trace hc.positive) hc.zero)

theorem SimpleMark.two_germ (hc : SimpleMark f p) (h₁ : first f p=0) (h₂ : 0 < second f p*s) :
    PathGerm (grown s 2 f p) (f,p) :=
  hc.germ (m:=1) (quintic hc.zero hc.trace hc.positive h₁ h₂)
    (fun _ B P => rank_two B (zeroTrace hc.trace hc.positive) hc.zero P h₁ (left_ne_zero_of_mul h₂.ne'))

theorem SimpleMark.three_germ (hc : SimpleMark f p) (h₁ : first f p=0)
    (h₂ : second f p=0) (h₃ : third f p*s < 0) : PathGerm (grown s 3 f p) (f,p) :=
  hc.germ (m:=2) (septic hc.zero hc.trace hc.positive h₁ h₂ h₃)
    (fun _ B P => rank_three B (zeroTrace hc.trace hc.positive) hc.zero P h₁ h₂ (left_ne_zero_of_mul h₃.ne))

end Chambers.Hopf

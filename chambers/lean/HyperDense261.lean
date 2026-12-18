import NoAnnulus261
import ClosedEvents261

/-! Density of regular fields away from multiple equilibria and
circuits. Maximize the total number of cycles locally, and use
simultaneous retention to make this local maximum hyperbolic. -/
open Function Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Perturb
open Chambers.Affine
variable {f g : Coeff}
def coefficients (F : FourCycles.Field) : Coeff :=
  ![F.X.c,F.X.x,F.X.y,F.X.xx,F.X.xy,F.X.yy,F.Y.c,F.Y.x,F.Y.y,F.Y.xx,F.Y.xy,F.Y.yy]

theorem field_coefficients (F : FourCycles.Field) : field (coefficients F) = F := rfl

theorem coefficients_field (f : Coeff) : coefficients (field f) = f := by
  ext i; fin_cases i <;> rfl

def deform (f : Coeff) (u : FourCycles.Retention.Affine) (t : ℝ) :=
  coefficients (FourCycles.Retention.perturb (field f) u t)

theorem deform_start (u : FourCycles.Retention.Affine) : deform f u 0 = f := by
  rw [deform,FourCycles.Retention.perturb_zero,coefficients_field]

theorem deform_cont (u : FourCycles.Retention.Affine) : Continuous (deform f u) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp [deform,coefficients,FourCycles.Retention.perturb,FourCycles.Retention.Affine.perturb] <;>
    fun_prop


theorem deform_field (f : Coeff) (u : FourCycles.Retention.Affine) (t : ℝ) :
    field (deform f u t) = FourCycles.Retention.perturb (field f) u t := rfl

theorem deform_limit (u : FourCycles.Retention.Affine) :
    Tendsto (deform f u) (𝓝[>] 0) (𝓝 f) := by
  have hc := (deform_cont (f:=f) u).tendsto 0
  rw [deform_start u] at hc
  exact hc.mono_left nhdsWithin_le_nhds

def strong (f : Coeff) := {G ∈ (field f).cycles | (field f).hyperbolic G}
theorem strong_sub (f : Coeff) : strong f ⊆ (field f).cycles := fun _ h => h.1

theorem hyper_sub (f : Coeff) (p : Plane) : (field f).hyperbolicNest p ⊆ strong f :=
  fun _ h => ⟨h.1.1,h.2⟩

theorem strong_pair (f : Coeff) {p q : Plane} (he : p ≠ q) :
    ((field f).hyperbolicNest p).encard + ((field f).hyperbolicNest q).encard ≤
      (strong f).encard := by
  have hs (r : Plane) : (field f).hyperbolicNest r ⊆ (field f).nest r := fun _ h => h.1
  have hd := ((FourCycles.disk_marks _).disjoint he).mono (hs p) (hs q)
  rw [←Set.encard_union_eq hd]
  exact Set.encard_mono (Set.union_subset (hyper_sub f p) (hyper_sub f q))

theorem retain_all (f : Coeff) : ∃ᶠ g in 𝓝 f, (field f).cycles.encard ≤ (strong g).encard := by
  rcases FourCycles.nest_alternatives (FourCycles.disk_marks (field f))
    (FourCycles.good_two (field f)) (FourCycles.two_nest_distribution (field f)) with
      ⟨p,hp⟩ | ⟨p,q,he,hm,hq⟩
  · obtain ⟨n,hn⟩ := (nest_finite f p).exists_encard_eq_coe
    rw [hp,hn]
    by_cases h0 : n = 0
    · subst n
      apply Eventually.frequently
      exact Eventually.of_forall fun _ => bot_le
    obtain ⟨u,z,_,_,hh⟩ := FourCycles.Retention.one_nest_physical (Nat.pos_of_ne_zero h0) hn.ge
    apply (deform_limit u).frequently
    apply Eventually.frequently
    filter_upwards [hh] with t ht
    rw [←deform_field] at ht
    exact ht.trans (Set.encard_mono (hyper_sub _ _))
  · have hp : p ∈ (field f).marks := by simp [hm]
    obtain ⟨n,hn⟩ := (nest_finite f p).exists_encard_eq_coe
    have h₀ : 0 < ((field f).nest p).encard := Set.encard_pos.2 hp
    rw [hn] at h₀
    have h' : 0 < n := by exact_mod_cast h₀
    obtain ⟨u,z,w,_,_,_,_,hh⟩ := FourCycles.Retention.two_nests_physical he h'
      (show 0 < (1:ℕ) by decide) hn.ge hq.ge
    rw [(FourCycles.disk_marks _).pair hm,Set.encard_union_eq ((FourCycles.disk_marks _).disjoint he),
      hn,hq]
    apply (deform_limit u).frequently
    apply Eventually.frequently
    filter_upwards [hh] with t ht
    rw [←deform_field] at ht
    exact (add_le_add ht.2.1 ht.2.2).trans (strong_pair _ ht.1)

def unobstructed : Set Coeff := {f | ¬badFinite f ∧ ¬badInfinity f ∧ ¬circuit f}

theorem open_unobstructed : IsOpen unobstructed := by
  apply isOpen_iff_mem_nhds.mpr
  rintro f ⟨ha,hb,hc⟩
  filter_upwards [equilibrium_hyperbolicity_persists ha hb,Limit.no_circuit_near ha hb hc]
    with g hg hc
  exact ⟨hg.1,hg.2,hc⟩

theorem regular_of_strong (hf : f ∈ unobstructed)
    (h : (field f).cycles.encard ≤ (strong f).encard) : f ∈ U := by
  have he := (cycles_finite f).eq_of_subset_of_encard_le' (strong_sub f) h
  have hn : ¬neutral f := Capture.nonneutral_of_hyperbolic fun _ hg =>
    (he.symm.subset (Annulus.orbit_isolated hf.1 hf.2.1 hf.2.2 hg)).2
  apply (regular_iff _).2
  rintro (h|h|h|h)
  · exact hf.1 h
  · exact hf.2.1 h
  · exact hn h
  · exact hf.2.2 h

theorem open_max {V : Set Coeff} (ho : IsOpen V) (hne : V.Nonempty)
    (hv : V ⊆ unobstructed) :
    ∃ g ∈ V, g ∈ U ∧ ∀ f ∈ V, (field f).cycles.encard ≤ (field g).cycles.encard := by
  let K := fun g => (field g).cycles.ncard
  have hsub : K '' V ⊆ Iic (4:ℕ) := by
    rintro _ ⟨f,hf,rfl⟩
    have hh := (FourCycles.theorem_1_1 (field f)).2.1
    rw [←(cycles_finite f).cast_ncard_eq] at hh
    change (field f).cycles.ncard ≤ 4
    exact_mod_cast hh
  have hfin := (Set.finite_Iic (4:ℕ)).subset hsub
  obtain ⟨_,⟨f,hf,rfl⟩,hm⟩ := hfin.isCompact.exists_isGreatest (hne.image K)
  have hmax (g) (hg : g ∈ V) : (field g).cycles.encard ≤ (field f).cycles.encard := by
    have hh : (field g).cycles.ncard ≤ (field f).cycles.ncard := hm ⟨g,hg,rfl⟩
    rw [←(cycles_finite f).cast_ncard_eq,←(cycles_finite g).cast_ncard_eq]
    exact_mod_cast hh
  obtain ⟨g,hg,hg'⟩ := ((retain_all f).and_eventually (ho.mem_nhds hf)).exists
  have hs := hg.trans (encard_mono (strong_sub g))
  exact ⟨g,hg',regular_of_strong (hv hg') ((hmax g hg').trans hg),fun y hy => (hmax y hy).trans hs⟩

/-- An arbitrarily small perturbation may increase the total,
but there is one in U which loses no cycles in the count. -/
theorem approximate (hf : f ∈ unobstructed) :
    ∃ᶠ g in 𝓝 f, g ∈ U ∧ (field f).cycles.encard ≤ (field g).cycles.encard := by
  intro hn
  obtain ⟨V,hs,ho,hm⟩ := mem_nhds_iff.mp (hn.and (open_unobstructed.mem_nhds hf))
  obtain ⟨g,hg,hu,he⟩ := open_max ho ⟨f,hm⟩ (fun _ h => (hs h).2)
  exact (hs hg).1 ⟨hu,he _ hm⟩

end Chambers.Perturb

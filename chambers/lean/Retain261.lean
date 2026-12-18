import CycleCount261
import Occupied261
import FourCycles.PhysicalRetention

/-! Local continuation of each nest. The lower inequality in the full
coefficient space is unconditional. Summing over the implicit branches
reduces the reverse inequality to upper semicontinuity of the total
number of isolated orbits. -/
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
namespace Chambers.Affine

variable {f : Coeff} {p : Plane}

theorem cycles_finite (f : Coeff) : (field f).cycles.Finite :=
  Set.finite_of_encard_le_coe (FourCycles.theorem_1_1 (field f)).2.1

theorem nest_finite (f : Coeff) (p : Plane) : ((field f).nest p).Finite :=
  (cycles_finite f).subset (fun _ h => h.1)

theorem physical_params : Continuous (fun g : Coeff => FourCycles.Flow.coefficients (field g)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [field,FourCycles.Flow.coefficients] <;> constructor <;> fun_prop

theorem nest_hyperbolic (hf : f ∈ U) (p : Plane) :
    (field f).nest p = (field f).hyperbolicNest p := by
  exact Subset.antisymm
    (fun _ h => ⟨h,Return.orbit_hyperbolic (nonneutral hf) h.1.1⟩) (fun _ h => h.1)

theorem nest_lower (hf : f ∈ U) (p : Plane) :
    ∀ᶠ v : Coeff × Plane in 𝓝 (f,p), vel v.1 v.2 = 0 →
      ((field f).nest p).encard ≤ ((field v.1).nest v.2).encard := by
  by_cases hp : occupied f p
  swap
  · have he : (field f).nest p = ∅ := Set.not_nonempty_iff_eq_empty.mp hp
    simp [he]
  obtain ⟨e⟩ := FourCycles.Retention.continuation (occupied_good hp)
  obtain ⟨n,hn⟩ := (nest_finite f p).exists_encard_eq_coe
  have hh := FourCycles.Retention.persists e ((nest_hyperbolic hf p) ▸ hn.ge)
  have hlim : Tendsto (fun v : Coeff × Plane => FourCycles.Flow.coefficients (field v.1))
      (𝓝 (f,p)) (𝓝 (FourCycles.Flow.coefficients (field f))) :=
    (physical_params.comp continuous_fst).tendsto _
  filter_upwards [hlim.eventually hh,hlim.eventually e.unique,
    (continuous_snd.tendsto (f,p)).eventually (e.openU.mem_nhds e.memU)] with v hv he hq hh
  have hzero : (field v.1).eval v.2 = 0 := (field_eval _ _).trans hh
  rw [←(he v.2 hq).1 hzero, FourCycles.Flow.field_coefficients] at hv
  rw [hn]
  exact hv.trans (Set.encard_mono (fun _ h => h.1))

-- Working with finite cardinalities permits cancellation in the sum.
theorem sum_nests (f : Coeff) (S : Finset Plane) (b : Plane → Plane)
    (hb : BijOn b (↑S : Set Plane) (zeros f)) :
    (field f).cycles.ncard = ∑ p ∈ S, ((field f).nest (b p)).ncard := by
  classical
  let N := fun p => (field f).nest (b p)
  have cover : (field f).cycles = ⋃ p ∈ S, N p := by
    ext G
    simp only [Set.mem_iUnion]
    constructor
    · intro hG
      obtain ⟨q,hq,he⟩ := (FourCycles.disk_marks _).cover hG
      obtain ⟨p,hp,rfl⟩ := hb.2.2 (occupied_focus hq).1
      exact ⟨p,hp,he⟩
    · rintro ⟨p,_,hp⟩
      exact hp.1
  have eqn (T : Finset Plane) (ht : T ⊆ S) :
      (⋃ p ∈ T, N p).ncard = ∑ p ∈ T, (N p).ncard := by
    induction T using Finset.induction with
    | empty => simp
    | insert x T hn ih =>
      have hT : T ⊆ S := (Finset.subset_insert _ _).trans ht
      have hx := ht (Finset.mem_insert_self x T)
      have hd : Disjoint (N x) (⋃ p ∈ T, N p) := by
        apply Set.disjoint_left.2
        intro G hG h'
        obtain ⟨p,hp,h⟩ := Set.mem_iUnion₂.mp h'
        have hne : b x ≠ b p := by
          intro he
          exact hn ((hb.2.1 hx (hT hp) he).symm ▸ hp)
        exact Set.disjoint_left.1 ((FourCycles.disk_marks _).disjoint hne) hG h
      have hf : (⋃ p ∈ T, N p).Finite := (cycles_finite f).subset (by
        intro G h
        obtain ⟨p,_,hp⟩ := Set.mem_iUnion₂.mp h
        exact hp.1)
      rw [Finset.set_biUnion_insert,Set.ncard_union_eq hd (nest_finite _ _) hf,
        ih hT, Finset.sum_insert hn]
  rw [cover]
  exact eqn S (by rfl)

theorem follow_counts (hf : f ∈ U) :
    ∃ b : Plane → Coeff → Plane, (∀ p ∈ zeros f, Zeros.Branch f p (b p)) ∧
      ∀ᶠ g in 𝓝 f, (field f).cycles.encard ≤ (field g).cycles.encard ∧
        ((field g).cycles.encard ≤ (field f).cycles.encard →
          ∀ p ∈ zeros f, sizes g (b p g) = sizes f p) := by
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections (regular_of_mem hf) (simple_of_mem hf)
  refine ⟨b,hb,?_⟩
  have hfz := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  let S := hfz.toFinset
  have he : (S : Set Plane) = zeros f := hfz.coe_toFinset
  have hk (p : Plane) (hp : p ∈ S) :
      ∀ᶠ g in 𝓝 f, ((field f).nest p).ncard ≤ ((field g).nest (b p g)).ncard := by
    have bran := hb p (hfz.mem_toFinset.mp hp)
    have ht : Tendsto (fun g => (g,b p g)) (𝓝 f) (𝓝 (f,p)) := by
      simpa only [id_eq,bran.start] using (continuousAt_id.prodMk bran.continuous).tendsto
    filter_upwards [ht.eventually (nest_lower hf p),bran.solves] with g hg hg'
    have h := hg hg'
    rw [←(nest_finite f p).cast_ncard_eq,←(nest_finite g _).cast_ncard_eq] at h
    exact_mod_cast h
  filter_upwards [hbij,(Finset.eventually_all S).2 hk] with g hg hk
  have ha : (field f).cycles.ncard = ∑ p ∈ S, ((field f).nest p).ncard :=
    sum_nests f S id (by rw [he]; exact bijOn_id _)
  have hh : (field g).cycles.ncard = ∑ p ∈ S, ((field g).nest (b p g)).ncard :=
    sum_nests g S (fun p => b p g) (by rwa [he])
  have ht : (field f).cycles.encard ≤ (field g).cycles.encard := by
    rw [←(cycles_finite f).cast_ncard_eq,←(cycles_finite g).cast_ncard_eq,ha,hh]
    exact_mod_cast Finset.sum_le_sum hk
  refine ⟨ht,fun hn p hp => ?_⟩
  have h' := le_antisymm hn ht
  have hn' : (field f).cycles.ncard = (field g).cycles.ncard := congrArg ENat.toNat h'.symm
  rw [ha,hh] at hn'
  have hmark := (Finset.sum_eq_sum_iff_of_le hk).1 hn' p (hfz.mem_toFinset.mpr hp)
  apply Prod.ext h'
  change ((field g).nest (b p g)).encard = ((field f).nest p).encard
  rw [←(nest_finite f p).cast_ncard_eq,←(nest_finite g _).cast_ncard_eq,hmark]

theorem cycle_lower (hf : f ∈ U) :
    ∀ᶠ g in 𝓝 f, (field f).cycles.encard ≤ (field g).cycles.encard := by
  obtain ⟨_,_,hh⟩ := follow_counts hf
  exact hh.mono fun _ h => h.1

theorem orbit_lower (hf : f ∈ U) :
    ∀ᶠ g in 𝓝 f, (sphereOrbits f).encard ≤ (sphereOrbits g).encard := by
  filter_upwards [open_U.mem_nhds hf,cycle_lower hf] with g hg he
  rw [sphere_count_eq (nonneutral hf),sphere_count_eq (nonneutral hg)]
  exact he

/-- This excludes new closed orbits near f after the known ones
have been continued. It is an explicit analytic obligation. -/
def UpperAt (f : Coeff) :=
  ∀ᶠ g in 𝓝 f, (sphereOrbits g).encard ≤ (sphereOrbits f).encard

def UpperEverywhere := ∀ f ∈ U, UpperAt f

theorem UpperAt.of_four (hf : f ∈ U) (h : (sphereOrbits f).encard = 4) : UpperAt f := by
  filter_upwards [open_U.mem_nhds hf] with g hg
  rw [h]
  exact (sphere_bound hg).1

theorem UpperAt.stable (ha : UpperAt f) (hf : f ∈ U) :
    ∀ᶠ g in 𝓝 f, (field g).cycles.encard = (field f).cycles.encard := by
  filter_upwards [ha,open_U.mem_nhds hf,cycle_lower hf] with g hh hg he
  rw [sphere_count_eq (nonneutral hf),sphere_count_eq (nonneutral hg)] at hh
  exact le_antisymm hh he

theorem UpperAt.mark (ha : UpperAt f) (hf : f ∈ U) (hp : vel f p = 0) :
    ∀ᶠ v : Coeff × Plane in 𝓝 (f,p), vel v.1 v.2 = 0 → sizes v.1 v.2 = sizes f p := by
  obtain ⟨b,hb,hh⟩ := follow_counts hf
  filter_upwards [(continuous_fst.tendsto (f,p)).eventually (hh.and (ha.stable hf)),
    (hb p hp).unique] with v hv he hzero
  rw [←he hzero]
  exact hv.1.2 hv.2.le p hp

/-- On the discriminant complement only the upper inequality remains
to prove for local constancy of the orbit count. -/
theorem upper_iff_constant :
    UpperEverywhere ↔ IsLocallyConstant (fun f : U => (sphereOrbits f.val).encard) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  constructor
  · intro h f
    filter_upwards [(continuous_subtype_val.tendsto f).eventually
      ((h f f.2).and (orbit_lower f.2))] with g hg
    exact le_antisymm hg.1 hg.2
  · intro h f hf
    obtain ⟨V,hV,hV'⟩ := mem_nhds_subtype U (⟨f,hf⟩:U) _ |>.1 (h ⟨f,hf⟩)
    filter_upwards [hV,open_U.mem_nhds hf] with g hg hu
    exact (hV' (show (⟨g,hu⟩:U) ∈ Subtype.val ⁻¹' V from hg)).le

end Chambers.Affine

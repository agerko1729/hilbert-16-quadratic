module

public import FourCycles.PhysicalRetention
public import FourCycles.Geometry

@[expose] public section

/-!
# Hyperbolic lower counts in the whole plane

Assemble the one- and two-nest forms of Lemma 2.3. The threshold is
arbitrary and finite. Neither the global upper bound nor the distribution
theorem is needed. This also gives openness in all twelve coefficients.
-/

namespace FourCycles
open Set Filter
open scoped Topology
noncomputable section

def Field.hyperbolicCycles (F : Field) : Set Orbit :=
  {Γ ∈ F.cycles | F.hyperbolic Γ}

namespace Retention

variable {F : Field} {n : ℕ}

/-- Allocate a finite quota among the occupied nests. We do not need
finiteness of either nest, or even of the set being counted. -/
private theorem allocate {S : Set Orbit} (hs : S ⊆ F.cycles) (hn : (n : ℕ∞) ≤ S.encard) :
    (∃ a, (n : ℕ∞) ≤ (S ∩ F.nest a).encard) ∨
    ∃ (a b : Plane) (k l : ℕ), a ≠ b ∧ 0 < k ∧ 0 < l ∧
      (n : ℕ∞) ≤ (k : ℕ∞) + l ∧
      (k : ℕ∞) ≤ (S ∩ F.nest a).encard ∧ (l : ℕ∞) ≤ (S ∩ F.nest b).encard := by
  have hd := disk_marks F
  by_cases hm : F.marks.encard ≤ 1
  · obtain ⟨a,he⟩ := hd.one hm
    exact .inl ⟨a,hn.trans (encard_mono (subset_inter (Subset.refl S) (hs.trans he.subset)))⟩
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_encard_iff.mp (lt_of_not_ge hm)
  have hp : F.marks = {a,b} := by
    apply Eq.symm
    apply (Set.toFinite {a,b}).eq_of_subset_of_encard_le
      (insert_subset ha (singleton_subset_iff.mpr hb))
    rw [encard_pair hab]
    exact (encard_mono hd.subset_good).trans (good_two F)
  have he : S ⊆ S ∩ F.nest a ∪ S ∩ F.nest b := by
    rw [← inter_union_distrib_left,← hd.pair hp]
    exact subset_inter (Subset.refl S) hs
  have h := hn.trans ((encard_mono he).trans (encard_union_le _ _))
  by_cases h₁ : (n : ℕ∞) ≤ (S ∩ F.nest a).encard
  · exact .inl ⟨a,h₁⟩
  by_cases h₂ : (n : ℕ∞) ≤ (S ∩ F.nest b).encard
  · exact .inl ⟨b,h₂⟩
  have ea := ENat.natCast_toNat (ne_top_of_lt (lt_of_not_ge h₁))
  have eb := ENat.natCast_toNat (ne_top_of_lt (lt_of_not_ge h₂))
  refine .inr ⟨a,b,_,_,hab,?_,?_,by rwa [ea,eb],ea.le,eb.le⟩
  · exact Nat.pos_of_ne_zero fun hz => h₂ (by rw [← ea,hz,Nat.cast_zero,zero_add] at h; exact h)
  · exact Nat.pos_of_ne_zero fun hz => h₁ (by rw [← eb,hz,Nat.cast_zero,add_zero] at h; exact h)

private theorem single (F : Field) (a : Plane) :
    F.hyperbolicNest a ⊆ F.hyperbolicCycles := fun _ h => ⟨h.1.1,h.2⟩

private theorem both {a b : Plane} (hab : a ≠ b) :
    (F.hyperbolicNest a).encard + (F.hyperbolicNest b).encard ≤ F.hyperbolicCycles.encard := by
  have hd : Disjoint (F.hyperbolicNest a) (F.hyperbolicNest b) :=
    ((disk_marks F).disjoint hab).mono (fun _ h => h.1) (fun _ h => h.1)
  rw [← encard_union_eq hd]
  exact encard_mono (union_subset (single F a) (single F b))

/-- A single direction of the form `J ∇(a div F)` works for every
sufficiently small positive parameter. -/
theorem hyperbolic_line (hn : (n : ℕ∞) ≤ F.cycles.encard) :
    ∃ a : Affine, ∀ᶠ t in 𝓝[>] (0:ℝ),
      (n : ℕ∞) ≤ (perturb F a t).hyperbolicCycles.encard := by
  by_cases hz : n = 0
  · exact ⟨Affine.const 0,Eventually.of_forall fun _ => by simp [hz]⟩
  rcases allocate (Subset.refl F.cycles) hn with ⟨a,ha⟩ | ⟨a,b,k,l,hab,hk,hl,h,ha,hb⟩
  · obtain ⟨u,z,_,_,hu⟩ := one_nest_physical (Nat.pos_of_ne_zero hz)
      (ha.trans (encard_mono inter_subset_right))
    refine ⟨u,?_⟩
    filter_upwards [hu] with t ht
    exact ht.trans (encard_mono (single _ _))
  · obtain ⟨u,z,w,_,_,_,_,hu⟩ := two_nests_physical hab hk hl
      (ha.trans (encard_mono inter_subset_right)) (hb.trans (encard_mono inter_subset_right))
    refine ⟨u,?_⟩
    filter_upwards [hu] with t ht
    exact h.trans ((add_le_add ht.2.1 ht.2.2).trans (both ht.1))

private theorem continue_part {a : Plane} (hn : 0 < n)
    (ha : (n : ℕ∞) ≤ (F.hyperbolicCycles ∩ F.nest a).encard) :
    ∃ e : Continuation F a, ∀ᶠ c in 𝓝 (Flow.coefficients F),
      (n : ℕ∞) ≤ ((Flow.field c).hyperbolicNest (e.point c)).encard := by
  obtain ⟨Γ,_,hg⟩ := enumerate ha
  obtain ⟨e⟩ := continuation (mark_good (hg ⟨0,hn⟩).2)
  exact ⟨e,persists e (ha.trans (encard_mono fun _ h => ⟨h.2,h.1.2⟩))⟩

theorem hyperbolic_near (hn : (n : ℕ∞) ≤ F.hyperbolicCycles.encard) :
    ∀ᶠ c in 𝓝 (Flow.coefficients F), (n : ℕ∞) ≤ (Flow.field c).hyperbolicCycles.encard := by
  by_cases hz : n = 0
  · simp [hz]
  rcases allocate (F := F) (fun _ h => h.1) hn with ⟨a,ha⟩ | ⟨a,b,k,l,hab,hk,hl,h,ha,hb⟩
  · obtain ⟨e,he⟩ := continue_part (Nat.pos_of_ne_zero hz) ha
    filter_upwards [he] with c hc
    exact hc.trans (encard_mono (single _ _))
  · obtain ⟨e,he⟩ := continue_part hk ha
    obtain ⟨f,hf⟩ := continue_part hl hb
    have hd := (e.continuous.sub f.continuous).eventually_ne
      (show e.point _ - f.point _ ≠ 0 by rw [e.start,f.start]; exact sub_ne_zero.mpr hab)
    filter_upwards [he,hf,hd] with c hc hc' hne
    exact h.trans ((add_le_add hc hc').trans (both (sub_ne_zero.mp hne)))

end Retention
end
end FourCycles

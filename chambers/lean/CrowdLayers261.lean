import CrowdReached261
import CrowdCount261
import AscendOther261
import DuplexPortJoin261
import DuplexReach261
import Sum261261

/-! Exact count in the marked source family with one infinity direction
and two occupied nests. -/
open Set
noncomputable section
namespace Chambers.Dual
open Chambers.Affine
theorem possibilities {s : ℝ} (x : Fields s) :
    sizes x 0=(2,1) ∨ sizes x 0=(3,2) ∨ sizes x 0=(3,1) ∨
    sizes x 0=(4,3) ∨ sizes x 0=(4,1) := by
  have ht := (FourCycles.theorem_1_1 (field x)).2
  have hm : 0∈(field x).marks := x.2.2.2.2.2.1
  by_cases hc : (field x).cycles.encard=4
  · obtain ⟨a,b,_,he,_,_,ha,hb⟩ := ht.2 hc
    rw [he] at hm
    rcases hm with h|h
    · exact .inr (.inr (.inr (.inl (Prod.ext hc (h ▸ ha)))))
    exact .inr (.inr (.inr (.inr (Prod.ext hc (h ▸ hb)))))
  have hp : 1≤(sizes x 0).2 := one_le_encard_iff_nonempty.mpr hm
  have hlt : (sizes x 0).2<(sizes x 0).1 :=
    lt_of_le_of_ne (encard_mono (fun _ h=>h.1)) x.2.2.2.2.2.2.symm
  have hmax : (sizes x 0).1<4 := lt_of_le_of_ne ht.1 hc
  obtain ⟨i,hi⟩ := ENat.ne_top_iff_exists.mp hmax.ne_top
  obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  rw [←hi,←hj] at hlt
  rw [←hi] at hmax
  rw [←hj] at hp
  have h₁ : i<4 := by exact_mod_cast hmax
  have h₂ : j < i := by exact_mod_cast hlt
  have h₃ : 1≤j := by exact_mod_cast hp
  have h₄ : i=2 ∧ j=1 ∨ i=3 ∧ j=2 ∨ i=3 ∧ j=1 := by omega
  rcases h₄ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (Prod.ext hi.symm hj.symm)
  · exact .inr (.inl (Prod.ext hi.symm hj.symm))
  exact .inr (.inr (.inl (Prod.ext hi.symm hj.symm)))

theorem tied_pair {s : ℝ} {x : Fields s} (h : ConnectedComponents.mk x∈Tied.subset s) :
    sizes x 0=(2,1) := by
  obtain ⟨y,hy,he⟩ := Tied.lifts _ h
  exact (congrArg Prod.snd (Hopf.row_eq he.symm)).trans hy

theorem plus_single : bins 1 unequalCounts (2,1)=5 := by
  have he : layer 1 unequalCounts (2,1)=Tied.subset 1 := by
    ext c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    constructor
    · rintro ⟨y,he,hy⟩
      rw [←he]
      rcases Tied.degree y with h|h
      · exact Tied.zero_degree h
      by_cases ht : (Zeros.saddles y).ncard=0
      · exact Fence.Parity.covered h ht hy
      exact Fence.Crowd.reached h ht
    exact fun h=>⟨x,rfl,tied_pair h⟩
  rw [bins,he,Tied.five]

theorem three_pop {x : Fields 1} (h : (sizes x 0).1=3) : Fence.Pop x.val := by
  have hn : sizes x 0≠(2,1) := by intro hh;rw [hh] at h;norm_num at h
  have ht := (Tied.degree x).resolve_left (fun he=>hn (tied_pair (Tied.zero_degree he)))
  exact Fence.Parity.profile ht (not_not.mp (fun hv=>hn (Fence.Crowd.exact ht hv)))

theorem plus_double {k : ℕ∞} (hk : k=2 ∨ k=1) : bins 1 unequalCounts (3,k)≤1 := by
  let f : layer 1 unequalCounts (3,k) → Fin 1 := fun _=>0
  have hi : Function.Injective f := by
    rintro ⟨_,x,rfl,hx⟩ ⟨_,y,rfl,hy⟩ _
    apply Subtype.ext
    apply Fence.Port.row (three_pop (congrArg Prod.fst hx)) (three_pop (congrArg Prod.fst hy)) _ (hx.trans hy.symm)
    rcases hk with rfl|rfl
    · exact .inl hx
    exact .inr hx
  simpa [bins] using Cardinal.mk_le_of_injective hi
end Chambers.Dual

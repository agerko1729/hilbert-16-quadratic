import AscendShelfRelease261
import AscendShelfQuintic261

/-! A convergent set of incoming pairs supplies a
uniform strict test after every small translation.
Only at an ordinary fold do we track a radius. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open Bautin (model)
open Bautin.Sky (Flight)
variable {x : U} {v : Site} {S : Set Site} {i b : ℝ}

def Prepared (S : Set Site) (v : Site) (i b : ℝ) :=
  ∃ (r : ℝ) (K : Set (Site × ℝ)),(v,r)∈closure K ∧ (∀ w∈K,w.1∈S) ∧
    ∀ᶠ z in 𝓝 ((v,r),(0:ℝ)),z.1∈insert (v,r) K → 0<z.2 →
      Focused (form (glide i b z.1.1 z.2)) → Pulse (glide i b z.1.1 z.2)

theorem ready (hv : v∈closure S)
    (hp : ∀ᶠ z in 𝓝 (v,(0:ℝ)), z.1∈insert v S → 0<z.2 →
      Focused (form (glide i b z.1 z.2)) → Pulse (glide i b z.1 z.2)) : Prepared S v i b := by
  refine ⟨0,S ×ˢ Set.univ,by rw [closure_prod_eq];exact ⟨hv,subset_closure (mem_univ _)⟩,fun _ h => h.1,?_⟩
  have hc : ContinuousAt (fun z : (Site × ℝ) × ℝ => (z.1.1,z.2)) ((v,0),0) := by fun_prop
  filter_upwards [hc.eventually hp] with z hz hK
  apply hz
  rcases hK with he|he
  · exact .inl (congrArg Prod.fst he)
  exact .inr he.1

theorem persistent (h : Approach x v) (hv : v∈closure S) (hp : Pulse v) (i b : ℝ) :
    Prepared S v i b := by
  apply ready hv
  have he := (regular h.range h.room_pos i b).continuousAt.tendsto
  simp only [same] at he
  exact (he.eventually (hp.near h.range.left)).mono fun _ h _ _ => h

theorem ordinary (h : Approach x v) (hv : v∈closure S) (hG : ∀ w∈S,GoodPair x w)
    (h₁ : grade h.chart<0) : ∀ᶠ b in 𝓝 (0:ℝ),Prepared S v h.chart.direction.A b := by
  by_cases hp : Pulse v
  · exact Eventually.of_forall (fun _ => persistent h hv hp _ _)
  have hn := (grade_neg h.focused).mp h₁
  obtain ⟨r,hr,hh⟩ := h.caught hv hG hn hp
  filter_upwards [release h hr hn hp] with b hb
  refine ⟨r,_,hh,fun _ h => h.1,?_⟩
  filter_upwards [hb] with z hz hK ht
  apply hz ht
  rcases hK with he|he
  · rw [he];exact sub_eq_zero.mpr hr.fix
  exact he.2

theorem quintic (h : Approach x v) (hv : v∈closure S) (hG : ∀ w∈S,GoodPair x w)
    (h₁ : grade h.chart=0) (h₅ : Focused.strength h.chart<5) :
    ∀ᶠ b in 𝓝 (0:ℝ),Prepared S v (-h.chart.direction.A) b := by
  filter_upwards [retreat h h₁ h₅] with b hb
  apply ready hv
  filter_upwards [hb] with z hz hK ht
  apply hz ht
  rcases hK with he|he
  · rw [he];exact h₁.le
  have hw := (hG _ he).2
  exact ((grade_neg hw.focus).mpr hw.first).le

theorem Approach.grade_le (h : Approach x v) : grade h.chart≤0 := by
  rcases h.strength.2.2 with he|⟨r,hr,hh⟩
  · exact ((grade_zero h.focused).mpr he).le
  apply le_of_lt
  apply (grade_neg h.focused).mpr
  by_contra! hn
  exact (h.focused.falls hn hr).not_ge hh

end Chambers.Ascend.Shelf
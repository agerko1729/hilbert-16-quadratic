import TwinWalk261
import VacantCover261
import ChartLower261

/-! Exact component counts for the four vacant rows with two
marks of equal stability and leading degree zero. -/
open Set
noncomputable section
namespace Chambers.Twin

theorem low {n : ℕ} {f : ↥U} (hn : Wheel.NoOrbit f) (hr : profile f = (n,2,2,0)) :
    ∃ a : Pair, a.Ready ∧ a.ρ = 0 ∧ angularTag a.top = n ∧ JoinedIn U f.val a.top := by
  have he := (Zeros.profile_index f.property).2
  simp only [profile,Zeros.counts,Prod.mk.injEq] at hr
  obtain ⟨a,h,hz,hj⟩ := reach f.property hn (by omega) (by omega)
  exact ⟨a,h,hz,(tags_eq (mk_eq_of_joined hj.joined_subtype)).1.symm.trans hr.1,hj⟩

theorem small_cover : VacantCover (1,2,2,0) 1 := by
  refine ⟨fun _ => small,?_⟩
  intro f hn hr
  obtain ⟨a,h,hz,ht,hj⟩ := low hn hr
  exact ⟨0,hj.trans (one h hz ht)⟩

theorem large_cover : VacantCover (3,2,2,0) 4 := by
  refine ⟨![large 1 false,large 1 true,large (-1) false,large (-1) true],?_⟩
  intro f hn hr
  obtain ⟨a,h,hz,ht,hj⟩ := low hn hr
  obtain ⟨i,b,hi,hb⟩ := three h hz ht
  have he := hj.trans hb
  rcases sq_eq_one_iff.mp hi with rfl|rfl <;> cases b
  · exact ⟨0,he⟩
  · exact ⟨1,he⟩
  · exact ⟨2,he⟩
  exact ⟨3,he⟩

theorem small_sources : (vacantRow (1,2,2,0)).encard = 1 := by
  apply small_cover.count
  intro i; fin_cases i; exact Chart.entries_all 15

theorem small_sinks : (vacantRow (1,2,0,2)).encard = 1 := by
  apply small_cover.reverse.count
  intro i; fin_cases i; exact Chart.entries_all 14

theorem large_sources : (vacantRow (3,2,2,0)).encard = 4 := by
  apply large_cover.count
  intro i; fin_cases i
  · exact Chart.row220_0
  · exact Chart.row220_1
  · exact Chart.row220_2
  exact Chart.row220_3

theorem large_sinks : (vacantRow (3,2,0,2)).encard = 4 := by
  apply large_cover.reverse.count
  intro i; fin_cases i
  · exact Chart.row202_0
  · exact Chart.row202_1
  · exact Chart.row202_2
  exact Chart.row202_3

end Chambers.Twin

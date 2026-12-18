import TrioGlue261
import VacantCover261
import ChartLower261

/-! Exact count for the two one-direction, three-mark mixed rows.
A symmetric nodal field joins both sides of the aligned family. -/
open Set
noncomputable section
namespace Chambers.Trio
open Chambers.Affine Wheel

def pivot : Coeff := ![-1,26/5,0,-1,0,1,0,0,0,0,-2,0]

theorem symmetry : reflect pivot = pivot := by funext i; fin_cases i <;> simp [pivot,reflect]
theorem pivot_spec : Spec pivot {(1/5,0)} {(0,-1),(0,1)} {(5,0)} := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩ hp
    have ha := congrArg Prod.fst hp
    have hb := congrArg Prod.snd hp
    simp [vel,hom,pivot] at ha hb
    rcases hb with hx|hy
    · subst x
      rcases sq_eq_one_iff.mp (show y^2 = 1 by linarith only [ha]) with rfl|rfl <;> simp
    subst y
    have he : (x-5)*(x-1/5) = 0 := by linarith only [ha]
    rcases mul_eq_zero.mp he with hz|hz <;> simp [sub_eq_zero.mp hz]
  all_goals simp only [mem_insert_iff,mem_singleton_iff,or_imp,forall_and,forall_eq]
  all_goals norm_num [pivot,vel,hom,tr,det,Prod.ext_iff]

theorem pivot_empty : pivot ∈ emptySubset := by
  have hs := pivot_spec
  refine Chart.nonfocal_empty ?_ (fun p hp hd => hs.hyper ⟨p,hp,.inl hd⟩) ?_
  · intro p hp
    have he := hs.cover _ hp
    simp only [mem_singleton_iff,mem_insert_iff] at he
    rcases he with rfl|(rfl|rfl)|rfl <;> norm_num [pivot,tr,det]
  apply infinity_regular
  · apply (leading_polynomial _).2
    left; norm_num [leadResultant,Binary.resultant,pivot]
  norm_num [delta,Binary.delta,pivot]

theorem pivot_profile : profile pivot = (1,1,2,1) := by
  rw [profile,pivot_spec.counts]
  norm_num [angularTag,Binary.angularClass,Binary.delta,pivot,Prod.ext_iff,ncard_insert_of_notMem]

theorem cover : VacantCover (1,1,2,1) 1 := by
  have hh := symmetric_bridge (f:=⟨pivot,pivot_empty.1⟩)
    ((noOrbit_iff_empty pivot_empty.1).mpr pivot_empty) pivot_profile symmetry
  refine ⟨fun _ => base 1,?_⟩
  intro f hf hr
  rcases sides hf hr with he|he
  · exact ⟨0,he⟩
  exact ⟨0,he.trans hh.symm⟩

theorem two_sources : (vacantRow (1,1,2,1)).encard = 1 := by
  apply cover.count
  intro i; fin_cases i; exact Chart.entries_all 13

theorem two_sinks : (vacantRow (1,1,1,2)).encard = 1 := by
  apply cover.reverse.count
  intro i; fin_cases i; exact Chart.entries_all 12

end Chambers.Trio

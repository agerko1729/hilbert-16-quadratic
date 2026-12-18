import ChartSamples261
import RationalLower261

/-! Thirty-nine distinct orbit-free coefficient-space components. -/
open Set Function
noncomputable section
namespace Chambers.Chart
open Chambers.Affine

def entries : Fin 39 → Profile × ℕ := ![
  ((1,0,0,0),0),
  ((3,0,0,0),0),
  ((3,2,0,0),0),
  ((1,1,0,1),0),
  ((1,1,1,0),0),
  ((3,1,0,1),0),
  ((3,1,1,0),0),
  ((3,3,0,1),0),
  ((3,3,1,0),0),
  ((1,0,1,1),0),
  ((3,0,1,1),0),
  ((1,2,1,1),0),
  ((1,1,1,2),0),
  ((1,1,2,1),0),
  ((1,2,0,2),0),
  ((1,2,2,0),0),
  ((3,0,2,0),0),
  ((3,0,0,2),0),
  ((3,1,0,3),0),
  ((3,1,0,3),1),
  ((3,1,1,2),0),
  ((3,1,1,2),1),
  ((3,1,1,2),2),
  ((3,1,2,1),0),
  ((3,1,2,1),1),
  ((3,1,2,1),2),
  ((3,1,3,0),0),
  ((3,1,3,0),1),
  ((3,2,0,2),0),
  ((3,2,0,2),1),
  ((3,2,0,2),2),
  ((3,2,0,2),3),
  ((3,2,1,1),0),
  ((3,2,1,1),1),
  ((3,2,1,1),2),
  ((3,2,2,0),0),
  ((3,2,2,0),1),
  ((3,2,2,0),2),
  ((3,2,2,0),3)]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3000000 in
theorem entries_inj : Injective entries := by
  unfold Injective entries; decide +kernel

theorem default_row {w : Profile} (he : ∃ f ∈ emptySubset, profile f = w)
    (hm : ¬Mixed w) (hd : ¬Double w) (ht : ¬Triple w) : Realized w 0 := by
  obtain ⟨f,hf,hp⟩ := he
  exact ⟨f,hf,hp,ink_default (hp.symm ▸ hm) (hp.symm ▸ hd) (hp.symm ▸ ht)⟩

set_option maxHeartbeats 2000000 in
theorem entries_all (i : Fin 39) : Realized (entries i).1 (entries i).2 := by
  fin_cases i
  · exact default_row (Chambers.Double.Witness.realized_empty 0) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 1) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 2) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 3) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 4) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 5) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 6) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 7) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 8) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 9) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 10) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 11) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 15) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 16) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 17) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact default_row (Chambers.Double.Witness.realized_empty 18) (by unfold Mixed; decide +kernel) (by unfold Double; decide +kernel) (by unfold Triple; decide +kernel)
  · exact row020
  · exact row002
  · exact row103_0
  · exact row103_1
  · exact row112_0
  · exact row112_1
  · exact row112_2
  · exact row121_0
  · exact row121_1
  · exact row121_2
  · exact row130_0
  · exact row130_1
  · exact row202_0
  · exact row202_1
  · exact row202_2
  · exact row202_3
  · exact row211_0
  · exact row211_1
  · exact row211_2
  · exact row220_0
  · exact row220_1
  · exact row220_2
  · exact row220_3

theorem empty_lower : 39 ≤ countEmpty := by
  choose f hf hrow hcolor using entries_all
  let v : Fin 39 → emptySubset := fun i => ⟨f i,hf i⟩
  have hi : Injective (fun i => ConnectedComponents.mk (v i)) := by
    intro i j h
    have h' := congrArg emptyMap_cont.connectedComponentsMap h
    change emptyMap_cont.connectedComponentsMap (ConnectedComponents.mk (v i)) =
      emptyMap_cont.connectedComponentsMap (ConnectedComponents.mk (v j)) at h'
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk] at h'
    exact entries_inj (Prod.ext
      ((hrow i).symm.trans ((profile_eq h').trans (hrow j)))
      ((hcolor i).symm.trans ((ink_eq h').trans (hcolor j))))
  simpa [countEmpty] using Cardinal.mk_le_of_injective hi

end Chambers.Chart

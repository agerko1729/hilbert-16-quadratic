import LastTypes261
import LastRows261
import StrandPairEnd261
import ReedSingleEnd261
/-! Sufficient component bounds for the one- and two-orbit layers. -/
open Set
noncomputable section
namespace Chambers.Last
open Chambers.Affine
theorem singleResolved:tally 1 1 1≤1:=by
  rw [←Sct.singles_count]
  exact encard_mono (image_mono (fun _ hx=>⟨one hx,hx.2.2⟩))
theorem doubleResolved:tally 2 1 1≤2:=by
  rw [←Sct.doubles_count]
  exact encard_mono (image_mono (fun _ hx=>⟨one hx,congrArg Prod.snd hx.2.2⟩))
theorem all (n:ℕ): (layer (-1) equalCounts (↑n,↑n)).encard≤
    tally n 2 0+tally n 1 1+tally n 3 1+tally n 2 2+tally n 1 3:=by
  let g (a b:ℕ) := ConnectedComponents.mk '' sector n a b
  have h: layer (-1) equalCounts (↑n,↑n)⊆g 2 0∪g 1 1∪g 3 1∪g 2 2∪g 1 3:=by
    rintro _ ⟨x,rfl,hx⟩
    have he (a b) (hh:pos x=a ∧ sad x=b):ConnectedComponents.mk x∈g a b:=⟨x,⟨hh.1,hh.2,hx⟩,rfl⟩
    rcases types x with ht|ht|ht|ht|ht
    · exact .inl (.inl (.inl (.inl (he _ _ ht))))
    · exact .inl (.inl (.inl (.inr (he _ _ ht))))
    · exact .inl (.inl (.inr (he _ _ ht)))
    · exact .inl (.inr (he _ _ ht))
    exact .inr (he _ _ ht)
  refine (encard_mono h).trans ((encard_union_le _ _).trans (add_le_add ?_ le_rfl))
  refine (encard_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact (encard_union_le _ _).trans (add_le_add (encard_union_le _ _) le_rfl)
theorem single (h:tally 1 2 0≤2) (j:tally 1 3 1≤4)
    (k:tally 1 2 2≤6) (l:tally 1 1 3≤1):bins (-1) equalCounts (1,1)≤14:=by
  apply (Cardinal.toENat_le_natCast (n:=14)).mp
  exact ((all 1).trans (add_le_add (add_le_add (add_le_add (add_le_add h singleResolved) j) k) l)).trans (by norm_num)
theorem double (h:tally 2 2 0≤2) (j:tally 2 3 1≤3)
    (k:tally 2 2 2≤4) (l:tally 2 1 3≤3):bins (-1) equalCounts (2,2)≤14:=by
  apply (Cardinal.toENat_le_natCast (n:=14)).mp
  exact ((all 2).trans (add_le_add (add_le_add (add_le_add (add_le_add h doubleResolved) j) k) l)).trans (by norm_num)
end Chambers.Last
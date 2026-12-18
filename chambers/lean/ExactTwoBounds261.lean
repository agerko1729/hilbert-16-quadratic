import AscendEachEight261

/-! Exact component count for two occupied nests. Only the two
    single-nest upper estimates remain in the numerical reduction. -/
open Set
noncomputable section
namespace Chambers
open Chambers.Affine

theorem two_nests_minus : minusCount unequalCounts=8 :=
  (count_minus unequalCounts).symm.trans Dual.exact_eight

theorem exact_iff_two_centered : ExactCount ↔ countOne 1≤13 ∧ countOne (-1)≤34 := by
  rw [exact_iff_three_centered,Dual.exact_eight]
  simp only [le_refl,and_true]

theorem exact_iff_two : ExactCount ↔ plusCount equalCounts≤13 ∧ minusCount equalCounts≤34 := by
  rw [exact_iff_three,two_nests_minus]
  simp only [le_refl,and_true]

theorem two_nests_weighted : 2*(countTwo 1+countTwo (-1))=34 := by
  rw [Dual.exact_nine,Dual.exact_eight]
  norm_num

/-- Ambient components containing a field with two distinct occupied marks. -/
def twoNestComponents : Set (ConnectedComponents U) :=
  {c | ∃f : U,ConnectedComponents.mk f=c ∧ ∃p q : Plane,occupied f.val p ∧ occupied f.val q ∧ p≠q}

theorem two_nests_exact : Cardinal.mk twoNestComponents=34 := by
  let E := Bool × BothSigns unequalCounts
  let u (c : E) : Expansion := .inr (.inr c)
  have covered (c : E) : expand (u c)∈twoNestComponents := by
    obtain ⟨y,hy,he⟩ := decode_witness (u c)
    have hu := decode_spec y
    rw [hy] at hu
    change Names (c.1,c.1) y.val c.2 at hu
    obtain ⟨p,hp,hn⟩ := hu.mark
    obtain ⟨q,hq,ho⟩ := second_mark hn
    exact ⟨y,he,p,q,hp.occ,ho,hq.symm⟩
  let v (c : E) : twoNestComponents := ⟨expand (u c),covered c⟩
  have hi : Function.Injective v := by
    intro a b he
    exact Sum.inr.inj (Sum.inr.inj (chamberExpansion.injective (congrArg Subtype.val he)))
  have hs : Function.Surjective v := by
    rintro ⟨_,f,rfl,p,q,hp,hq,he⟩
    have hn (s : Plane) : unequalCounts (sizes f.val s) :=
      fun h=>he ((unique_of_equal h hp).trans (unique_of_equal h hq).symm)
    obtain ⟨r,hr,hb⟩ := has_clockwise hp (hn p)
    obtain ⟨b,t,ht,hcw,hw⟩ := orient_clockwise f.property hr hb
    obtain ⟨c,hc⟩ := both_reach hr (hn r) ht hcw hw
    exact ⟨(b,c),Subtype.ext hc⟩
  rw [←Cardinal.mk_congr (Equiv.ofBijective v ⟨hi,hs⟩)]
  unfold E BothSigns
  simp only [Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_bool]
  exact two_nests_weighted
end Chambers

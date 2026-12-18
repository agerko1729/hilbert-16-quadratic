import DualProfile261
import DualChart261
import ShearTable261

/-! Finite algebraic data for the simultaneous-birth witnesses. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Dual
open Chambers.Affine
variable {a b c : ℝ} {q : Profile}

structure Test (a b c : ℝ) (q : Profile) : Prop where
  sec : 1 < a
  sign : b*(a-2*c)<0
  inf : ¬badInfinity (F a b c)
  poles : leadingTag (F a b c) ≠ 2 ∨ -3 ≤ beta a c ∨ (2*c = -3*a ∧ q.1=3)
  table : ∃ S P N : Set Plane,
    (∀ x, vel (F a b c) x = 0 → x=0 ∨ x=second ∨ x∈S ∨ x∈P ∨ x∈N) ∧
    (S ⊆ Zeros.saddles (F a b c)) ∧ (P ⊆ Zeros.sources (F a b c)) ∧ (N ⊆ Zeros.sinks (F a b c)) ∧
    (angularTag (F a b c),S.ncard,P.ncard+1,N.ncard+1) = q

theorem Test.data (h : Test a b c q) : SimpleZeros (F a b c) ∧ Hopf.twoLift (F a b c) = q := by
  obtain ⟨S,P,N,he,hs,hp,hn,hh⟩ := h.table
  let g := F a b c
  have ho : vel g 0 = 0 ∧ tr g 0 = 0 ∧ 0 < det g 0 := by
    obtain ⟨hz,ht,hd⟩ := Double.origin a b c 0
    exact ⟨hz,ht,hd.symm ▸ zero_lt_one⟩
  have ht : vel g second = 0 ∧ tr g second = 0 ∧ 0 < det g second := by
    obtain ⟨hz,ht,hd⟩ := Double.other a b c 0
    exact ⟨hz,ht,hd.symm ▸ sub_pos.mpr h.sec⟩
  constructor
  · intro x hx
    rcases he x hx with rfl|rfl|h|h|h
    · exact ho.2.2.ne'
    · exact ht.2.2.ne'
    · exact (hs h).2.ne
    · exact (hp h).2.1.ne'
    · exact (hn h).2.1.ne'
  have h₁ : Zeros.saddles (F a b c) = S := by
    refine Set.Subset.antisymm ?_ hs
    rintro x ⟨hx,hD⟩
    rcases he x hx with rfl|rfl|h|h|h
    · exact (hD.not_gt ho.2.2).elim
    · exact (hD.not_gt ht.2.2).elim
    · exact h
    · exact (hD.not_gt (hp h).2.1).elim
    · exact (hD.not_gt (hn h).2.1).elim
  have h₂ : Zeros.sources (F a b c) = P := by
    refine Set.Subset.antisymm ?_ hp
    rintro x ⟨hx,hD,hT⟩
    rcases he x hx with rfl|rfl|h|h|h
    · exact (hT.ne' ho.2.1).elim
    · exact (hT.ne' ht.2.1).elim
    · exact (hD.not_gt (hs h).2).elim
    · exact h
    · exact (hT.not_gt (hn h).2.2).elim
  have h₃ : Zeros.sinks (F a b c) = N := by
    refine Set.Subset.antisymm ?_ hn
    rintro x ⟨hx,hD,hT⟩
    rcases he x hx with rfl|rfl|h|h|h
    · exact (hT.ne ho.2.1).elim
    · exact (hT.ne ht.2.1).elim
    · exact (hD.not_gt (hs h).2).elim
    · exact (hT.not_gt (hp h).2.2).elim
    · exact h
  rwa [Hopf.twoLift,h₁,h₂,h₃]

theorem Test.clean (h : Test a b c q) : Hopf.Dual (F a b c) 0 second := by
  obtain ⟨hs,he⟩ := h.data
  apply Dual.clean h.sec h.sign h.inf hs
  have hn := (cert h.sec h.sign).no_circuit h.inf hs (separates h.sec h.sign)
  rcases h.poles with hb|hb|⟨hc,ht⟩
  · exact hn (.inl hb)
  · exact hn (.inr hb)
  exact chart_excludes h.sec h.sign hc h.inf hs ((congrArg Prod.fst he).trans ht)

theorem Test.near (h : Test a b c q) : ∀ᶠ t in 𝓝[>] (0:ℝ), let g := move a b c t
    g ∈ U ∧ 0 < tr g 0 ∧ tr g second < 0 ∧ CW g 0 ∧ profile g = q ∧
      sizes g 0 = (2,1) ∧ sizes g second = (2,1) := by
  have hc := h.clean
  obtain ⟨hp,ht,hu⟩ := Double.origin a b c 0
  obtain ⟨hq,hv,hw⟩ := Double.other a b c 0
  have hh := hc.profile hp ht (hu.symm ▸ zero_lt_one) hq hv (hw.symm ▸ sub_pos.mpr h.sec)
  filter_upwards [births h.sec h.sign hc,(limit a b c).eventually hh] with t he hm
  obtain ⟨hu,hp,hq,ha,hb⟩ := he
  obtain ⟨h₁,h₂,_⟩ := traces_move a b c t
  exact ⟨hu,hp,hq,ha,(hm h₁ h₂ hp hq).trans h.data.2,hb⟩

def sign (q : Profile) : ℝ := if q.1=1 then 1 else -1

theorem Test.realizes (h : Test a b c q) :
    ∃ y : sourceFields (Dual.sign q) unequalCounts, Hopf.row y = (q,2,1) := by
  obtain ⟨t,hu,ht,_,hc,hq,he,_⟩ := h.near.exists
  have ho : occupied (move a b c t) 0 := occupied_iff.mpr (by rw [he]; norm_num)
  have hs : sigma (move a b c t) = Dual.sign q := congrArg Dual.sign hq
  obtain ⟨y,hy⟩ := Hopf.center_row hu ho ht hc hs (Q:=unequalCounts) (by rw [he]; norm_num [unequalCounts])
  exact ⟨y,hy.trans (Prod.ext hq he)⟩

end Chambers.Dual

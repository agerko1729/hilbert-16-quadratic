import HyperDense261
import ShiGeometry261
import CircularLower261

/-! Regular representatives of two different marked four-cycle
types. Perturb Shi's field using the simultaneous hyperbolic
retention theorem. We do not assume that Shi's original isolated
cycles have non-unit multipliers. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.ShiGeometry
open Chambers.Affine
variable {f : Coeff} {p q : Plane}


theorem tags_near : ∀ᶠ g in 𝓝 base, sigma g = 1 ∧ leadingTag g = 2 := by
  let A := fun g : Coeff => Binary.orient (g 3) (g 4) (g 5) (g 9) (g 10) (g 11)
  have hpos : 0 < A base := by
    norm_num [A,base,Binary.orient,FourCycles.Shi.ν,FourCycles.Shi.a,
      FourCycles.Shi.b,FourCycles.Shi.δ,FourCycles.Shi.ε]
  have hc : Continuous A := by unfold A Binary.orient; fun_prop
  filter_upwards [continuous_delta.continuousAt.eventually_lt_const delta_neg,
    continuous_leadResultant.continuousAt.eventually_lt_const resultant_neg,
    hc.continuousAt.eventually_const_lt hpos] with g hd hr ha
  have h : angularTag g = 1 := by
    change (if 0 < delta g then 3 else 1) = 1
    rw [ite_eq_right hd.not_gt]
  refine ⟨by simp [sigma,h],?_⟩
  change (if leadResultant g < 0 then if A g < 0 then -2 else 2 else 0) = 2
  rw [ite_eq_left hr, ite_eq_right ha.not_gt]

/-- Arbitrarily near the upstream rational field there are event-free
quadratics with four periodic images. -/
theorem frequent_four : ∃ᶠ f in 𝓝 base, f ∈ U ∧ sigma f = 1 ∧ leadingTag f = 2 ∧
    ∃ p q, sizes f p = (4,3) ∧ sizes f q = (4,1) := by
  have hb : base ∈ Perturb.unobstructed := ⟨good_finite,good_infinity,no_circuit⟩
  have he : 4 ≤ (field base).cycles.encard := by rw [spec]; exact FourCycles.Shi.four_cycles
  refine ((Perturb.approximate hb).and_eventually tags_near).mono ?_
  intro g hg
  have ht := (FourCycles.theorem_1_1 (field g)).2
  have hc : (field g).cycles.encard = 4 := le_antisymm ht.1 (he.trans hg.1.2)
  obtain ⟨a,b,_,_,_,_,ha,hb⟩ := ht.2 hc
  exact ⟨hg.1.1,hg.2.1,hg.2.2,a,b,Prod.ext hc ha,Prod.ext hc hb⟩

theorem realize : ∃ y z : sourceFields 1 unequalCounts,
    signature y = (2,4,3) ∧ signature z = (2,4,1) := by
  obtain ⟨f,hf,hs,hl,p,q,hp,hq⟩ := frequent_four.exists
  have ha := occupied_iff.mpr (show (sizes f p).2 ≠ 0 by rw [hp]; norm_num)
  have hb := occupied_iff.mpr (show (sizes f q).2 ≠ 0 by rw [hq]; norm_num)
  obtain ⟨y,hy⟩ := source_signature hf ha hs (show unequalCounts _ by rw [hp]; norm_num [unequalCounts])
  obtain ⟨z,hz⟩ := source_signature hf hb hs (show unequalCounts _ by rw [hq]; norm_num [unequalCounts])
  exact ⟨y,z,by rw [hy,hp,hl],by rw [hz,hq,hl]⟩

theorem two : 2 ≤ countTwo 1 := by
  let r : Fin 2 → ℤ × ℕ∞ × ℕ∞ := ![(2,4,3),(2,4,1)]
  have hi : Injective r := by
    intro i j h
    have he := congrArg (fun x => x.2.2) h
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num [r] at he
  obtain ⟨y,z,hy,hz⟩ := realize
  apply source_lower 2 r hi
  intro i
  fin_cases i
  · exact ⟨y,hy⟩
  · exact ⟨z,hz⟩

theorem twelve_occupied : countEmpty + 12 ≤ B2 := by
  rw [count_decomposition]
  have h := Circles.two
  have h' := two
  calc
    _ = countEmpty + 4*(2+0) + 2*(2+0) := by norm_num [add_assoc]
    _ ≤ _ := by gcongr <;> exact bot_le

theorem twenty_seven : 27 ≤ B2 := by
  apply le_trans _ twelve_occupied
  calc
    (27 : Cardinal.{0}) = 15+12 := by norm_num
    _ ≤ _ := by gcongr; exact empty_fifteen

end Chambers.ShiGeometry


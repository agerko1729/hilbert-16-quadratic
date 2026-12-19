import Exact261

/-! Exact sector counts for a single occupied nest in the normalized
three-direction family. The arguments of `tally` count orbits, finite
nonsaddle equilibria, and finite saddle equilibria in that order.
The five upper estimates are sharp because they sum to the independent
lower estimate of fourteen in each row. -/

open Set Function
noncomputable section
namespace Chambers
open Chambers.Affine

namespace Last

private theorem full_row {a b c d e:ℕ∞} {A B C D E:ℕ}
    (ha:a≤A) (hb:b≤B) (hc:c≤C) (hd:d≤D) (he:e≤E)
    (hm:↑(A+B+C+D+E) ≤ a+b+c+d+e) :
    a=A ∧ b=B ∧ c=C ∧ d=D ∧ e=E := by
  obtain ⟨a,rfl⟩ := ENat.ne_top_iff_exists.mp ((ha.trans_lt (ENat.natCast_lt_top _)).ne_top)
  obtain ⟨b,rfl⟩ := ENat.ne_top_iff_exists.mp ((hb.trans_lt (ENat.natCast_lt_top _)).ne_top)
  obtain ⟨c,rfl⟩ := ENat.ne_top_iff_exists.mp ((hc.trans_lt (ENat.natCast_lt_top _)).ne_top)
  obtain ⟨d,rfl⟩ := ENat.ne_top_iff_exists.mp ((hd.trans_lt (ENat.natCast_lt_top _)).ne_top)
  obtain ⟨e,rfl⟩ := ENat.ne_top_iff_exists.mp ((he.trans_lt (ENat.natCast_lt_top _)).ne_top)
  have hm' : A+B+C+D+E ≤ a+b+c+d+e := by exact_mod_cast hm
  have ha' : a ≤ A := by exact_mod_cast ha
  have hb' : b ≤ B := by exact_mod_cast hb
  have hc' : c ≤ C := by exact_mod_cast hc
  have hd' : d ≤ D := by exact_mod_cast hd
  have he' : e ≤ E := by exact_mod_cast he
  have hr : a=A ∧ b=B ∧ c=C ∧ d=D ∧ e=E := by omega
  exact_mod_cast hr

theorem singles_exact :
    tally 1 2 0 = 2 ∧
    tally 1 1 1 = 1 ∧
    tally 1 3 1 = 4 ∧
    tally 1 2 2 = 6 ∧
    tally 1 1 3 = 1 := by
  have h : bins (-1) equalCounts (1,1) = 14 :=
    le_antisymm (exact_iff_pairs.mp exact261).1 OneOrbit.three
  have he : (layer (-1) equalCounts (1,1)).encard = 14 := by
    change Cardinal.toENat (bins (-1) equalCounts (1,1)) = 14
    rw [h]; norm_num
  have ht := all 1
  change (layer (-1) equalCounts (1,1)).encard ≤ _ at ht
  rw [he] at ht
  exact full_row (A:=2) (B:=1) (C:=4) (D:=6) (E:=1)
    Ascend.Dune.Zephyr.Tidepool.single singleResolved Skies.Median.singles Sct.Inlet.singles_count Portico.upper
    (by simpa using ht)

theorem doubles_exact :
    tally 2 2 0 = 2 ∧
    tally 2 1 1 = 2 ∧
    tally 2 3 1 = 3 ∧
    tally 2 2 2 = 4 ∧
    tally 2 1 3 = 3 := by
  have h : bins (-1) equalCounts (2,2) = 14 :=
    le_antisymm (exact_iff_pairs.mp exact261).2 Pairs.Three.bound
  have he : (layer (-1) equalCounts (2,2)).encard = 14 := by
    change Cardinal.toENat (bins (-1) equalCounts (2,2)) = 14
    rw [h]; norm_num
  have ht := all 2
  change (layer (-1) equalCounts (2,2)).encard ≤ _ at ht
  rw [he] at ht
  exact full_row (A:=2) (B:=2) (C:=3) (D:=4) (E:=3)
    Ascend.Dune.double doubleResolved Skies.Median.doubles Sct.Inlet.doubles_count Hinge.Pier.upper
    (by simpa using ht)

end Last

end Chambers

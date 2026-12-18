import OppOrder261
import OppOrbit261
import OuterRow261
open Set
noncomputable section
namespace Chambers.Opposite
open Chambers.Affine
open Chambers.Offset (form)
open FourCycles (DoubleParams)

theorem plus_angle : delta (form plus) < 0 := by
  norm_num [delta,Binary.delta,form,plus,make]

theorem plus_infinity : ¬badInfinity (form plus) := by
  refine infinity_regular ((leading_polynomial _).mpr (.inl ?_)) plus_angle.ne
  norm_num [leadResultant,Binary.resultant,form,plus,make]

theorem plus_both : Hopf.Both 1 3 2 := by
  have h := plus_box.outer plus_infinity
  have ht := Hopf.quintic (s:= -1) h.zero h.trace h.positive plus_first
    (by simpa using plus_second)
  exact h.both (n:=1) ht (Hopf.sigma_one plus_angle)

theorem minus_angle : 0 < delta (form minus) := by
  norm_num [delta,Binary.delta,form,minus,make]

theorem minus_infinity : ¬badInfinity (form minus) := by
  refine infinity_regular ((leading_polynomial _).mpr (.inl ?_)) minus_angle.ne'
  norm_num [leadResultant,Binary.resultant,form,minus,make]

theorem minus_both : Hopf.Both (-1) 3 2 := by
  have h := minus_box.outer minus_infinity
  have ht := Hopf.quintic (s:= -1) h.zero h.trace h.positive minus_first
    (by simpa using minus_second)
  exact h.both (n:=1) ht (Hopf.sigma_three minus_angle)

theorem large_angle : 0 < delta (form large) := by
  norm_num [delta,Binary.delta,form,large,make]

theorem large_infinity : ¬badInfinity (form large) := by
  refine infinity_regular ((leading_polynomial _).mpr (.inl ?_)) large_angle.ne'
  norm_num [leadResultant,Binary.resultant,form,large,make]

theorem large_both : Hopf.Both (-1) 4 3 := by
  have h := large_box.outer large_infinity
  have ht := Hopf.septic (s:=1) h.zero h.trace h.positive large_first large_second
    (by simpa using large_third)
  exact h.both (n:=2) ht (Hopf.sigma_three large_angle)

end Chambers.Opposite

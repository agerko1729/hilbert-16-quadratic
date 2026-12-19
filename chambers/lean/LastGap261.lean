import LastAdd261
namespace Chambers
open Chambers.Affine
theorem gap261 : B2=261 ∨ 265≤B2 := by
  by_cases h:ExactCount
  · exact .inl h
  right
  have hu: (34:Cardinal)<minusCount equalCounts:=lt_of_not_ge (fun hx=>h (exact_iff_one.mpr hx))
  have hv: (35:Cardinal)≤minusCount equalCounts:=by
    have he:Order.succ (↑(34:ℕ):Cardinal) ≤ minusCount equalCounts:=Order.succ_le_of_lt hu
    rw [Cardinal.succ_natCast] at he
    norm_num at he
    exact he
  rw [reduced_count]
  calc
    (265:Cardinal)=125+4*35:=by norm_num
    _ ≤ _:=by gcongr
end Chambers
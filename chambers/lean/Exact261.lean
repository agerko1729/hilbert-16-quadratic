import CrestLastTwo261
import AscendDuneDoubleBound261
import ZephyrWaveFinal261

/-! The chamber count refers to the complement of the closed cycle
discriminant defined in `Problem261`. -/

namespace Chambers

/-- The complement of the cycle discriminant in the real twelve-dimensional
space of planar quadratic fields has exactly 261 connected components. -/
theorem exact261 : B2 = 261 :=
  Last.two_bounds Ascend.Dune.Zephyr.Tidepool.single Ascend.Dune.double

/-- The same equality with the definition of the discriminant displayed. -/
theorem components261 :
    Cardinal.mk (ConnectedComponents
      (↥(closure {f : Coeff | badFinite f ∨ badInfinity f ∨ neutral f ∨ circuit f})ᶜ)) = 261 :=
  exact261

/-- In particular the components can be numbered by the integers from 0 to 260. -/
theorem enumeration261 : Nonempty (ConnectedComponents U ≃ Fin 261) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_fin]
  exact exact261

end Chambers

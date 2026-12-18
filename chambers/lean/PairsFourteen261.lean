import PairsTen261
import PairsFifth261
import PairsExtra261
import ExtraTint261
import PairTieRows261

/-! Fourteen different two-orbit classes with three
angular directions. The repeated row is distinguished
by the order of the two equal-sign angular indices. -/
noncomputable section
namespace Chambers.Pairs.Three
open Chambers.Affine Chambers.Signs

def data : Fin 14 → Label × Bool := ![
  (((3,3,1,0),(true,false,false,true)),true),
  (((3,3,1,0),(true,false,false,false)),false),
  (((3,1,1,0),(true,false,false,false)),false),
  (((3,1,1,0),(true,true,false,false)),false),
  (((3,2,1,1),(false,false,false,false)),false),
  (((3,2,1,1),(true,false,false,false)),false),
  (((3,2,2,0),(true,false,false,false)),false),
  (((3,0,2,0),(false,true,true,false)),false),
  (((3,0,1,1),(true,true,false,false)),false),
  (((3,1,2,1),(false,true,false,false)),false),
  (((3,1,2,1),(false,true,true,false)),false),
  (((3,1,2,1),(true,true,false,false)),false),
  (((3,3,1,0),(true,false,false,true)),false),
  (((3,2,1,1),(true,true,false,false)),false)]

set_option synthInstance.maxSize 512 in
theorem distinct : Function.Injective data := by decide +kernel

theorem observed (i : Fin 14) : has (data i) := by
  fin_cases i
  · exact peak pair01 color01 peak1
  · change has (((3,3,1,0),(true,false,false,false)),false)
    exact other (Ten.observed 1) (by decide +kernel)
  · change has (((3,1,1,0),(true,false,false,false)),false)
    exact other (Ten.observed 2) (by decide +kernel)
  · change has (((3,1,1,0),(true,true,false,false)),false)
    exact other (Ten.observed 3) (by decide +kernel)
  · change has (((3,2,1,1),(false,false,false,false)),false)
    exact other (Ten.observed 4) (by decide +kernel)
  · change has (((3,2,1,1),(true,false,false,false)),false)
    exact other (Ten.observed 5) (by decide +kernel)
  · change has (((3,2,2,0),(true,false,false,false)),false)
    exact other (Ten.observed 6) (by decide +kernel)
  · change has (((3,0,2,0),(false,true,true,false)),false)
    exact other (Ten.observed 7) (by decide +kernel)
  · change has (((3,0,1,1),(true,true,false,false)),false)
    exact other (Ten.observed 8) (by decide +kernel)
  · change has (((3,1,2,1),(false,true,false,false)),false)
    exact other (Ten.observed 9) (by decide +kernel)
  · change has (((3,1,2,1),(false,true,true,false)),false)
    apply other _ (by decide +kernel)
    exact observe pair17 color17 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,nm,np,sm,sp])
  · change has (((3,1,2,1),(true,true,false,false)),false)
    apply other _ (by decide +kernel)
    exact observe pair18 color18 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,nm,np,sm,sp])
  · exact peak pair19 color19 peak19
  · change has (((3,2,1,1),(true,true,false,false)),false)
    apply other _ (by decide +kernel)
    exact observe pair20 color20 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,nm,np,sm,sp])

theorem bound : 14 ≤ bins (-1) equalCounts (2,2) :=
  layer_lower augmented (fun _ _ h => Pairs.constant h) 14 data distinct observed

end Chambers.Pairs.Three

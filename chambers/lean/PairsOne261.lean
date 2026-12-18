import PairsFirst261
import PairsSecond261
import Leaf261
import PairRows261

noncomputable section
namespace Chambers.Pairs.One
open Chambers.Affine Chambers.Signs
def data : Fin 6 → Label := ![
  ((1,0,1,1),(false,true,false,false)),
  ((1,1,2,1),(false,true,false,false)),
  ((1,1,1,0),(true,false,false,false)),
  ((1,1,1,0),(false,false,false,false)),
  ((1,2,1,1),(true,false,false,false)),
  ((1,2,1,1),(false,false,false,false))]

theorem distinct : Function.Injective data := by decide +kernel

theorem observed (i : Fin 6) : sees 1 2 (data i) := by
  fin_cases i
  · change sees 1 2 ((1,0,1,1),(false,true,false,false))
    exact observe pair03 color03 (by norm_num) (by norm_num) (by simp [flags,Signs.single,np,nm,sp,sm])
  · change sees 1 2 ((1,1,2,1),(false,true,false,false))
    exact observe pair04 color04 (by norm_num) (by norm_num) (by simp [flags,Signs.single,np,nm,sp,sm])
  · change sees 1 2 ((1,1,1,0),(true,false,false,false))
    exact observe pair05 color05 (by norm_num) (by norm_num) (by simp [flags,Signs.single,np,nm,sp,sm])
  · change sees 1 2 ((1,1,1,0),(false,false,false,false))
    exact observe pair06 color06 (by norm_num) (by norm_num) (by simp [flags,Signs.single,np,nm,sp,sm])
  · change sees 1 2 ((1,2,1,1),(true,false,false,false))
    exact observe pair07 color07 (by norm_num) (by norm_num) (by simp [flags,Signs.single,np,nm,sp,sm])
  · change sees 1 2 ((1,2,1,1),(false,false,false,false))
    exact observe pair08 color08 (by norm_num) (by norm_num) (by simp [flags,Signs.single,np,nm,sp,sm])
    
theorem bound : 6 ≤ bins 1 equalCounts (2,2) :=
  lower 6 data distinct observed

end Chambers.Pairs.One

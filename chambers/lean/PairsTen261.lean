import PairsFirst261
import PairsThird261
import PairsFourth261
import Burnt261
import Orange261
import Peach261
import PairRows261

noncomputable section
namespace Chambers.Pairs.Ten
open Chambers.Affine Chambers.Signs
def data : Fin 10 → Label := ![
  ((3,3,1,0),(true,false,false,true)),
  ((3,3,1,0),(true,false,false,false)),
  ((3,1,1,0),(true,false,false,false)),
  ((3,1,1,0),(true,true,false,false)),
  ((3,2,1,1),(false,false,false,false)),
  ((3,2,1,1),(true,false,false,false)),
  ((3,2,2,0),(true,false,false,false)),
  ((3,0,2,0),(false,true,true,false)),
  ((3,0,1,1),(true,true,false,false)),
  ((3,1,2,1),(false,true,false,false))]

theorem distinct : Function.Injective data := by decide +kernel

theorem observed (i : Fin 10) : sees (-1) 2 (data i) := by
  fin_cases i
  · change sees (-1) 2 ((3,3,1,0),(true,false,false,true))
    exact observe pair01 color01 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,np,nm,sp,sm])
  · change sees (-1) 2 ((3,3,1,0),(true,false,false,false))
    exact observe pair02 color02 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,np,nm,sp,sm])
  · change sees (-1) 2 ((3,1,1,0),(true,false,false,false))
    exact observe pair09 color09 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,np,nm,sp,sm])
  · change sees (-1) 2 ((3,1,1,0),(true,true,false,false))
    exact observe pair10 color10 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,np,nm,sp,sm])
  · change sees (-1) 2 ((3,2,1,1),(false,false,false,false))
    exact observe pair11 color11 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,np,nm,sp,sm])
  · change sees (-1) 2 ((3,2,1,1),(true,false,false,false))
    exact observe pair12 color12 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,np,nm,sp,sm])
  · change sees (-1) 2 ((3,2,2,0),(true,false,false,false))
    exact observe pair13 color13 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,np,nm,sp,sm])
  · change sees (-1) 2 ((3,0,2,0),(false,true,true,false))
    exact observe pair14 color14 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,np,nm,sp,sm])
  · change sees (-1) 2 ((3,0,1,1),(true,true,false,false))
    exact observe pair15 color15 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,np,nm,sp,sm])
  · change sees (-1) 2 ((3,1,2,1),(false,true,false,false))
    exact observe pair16 color16 (by norm_num) (by norm_num) (by simp [flags,Signs.triple,np,nm,sp,sm])
    
theorem bound : 10 ≤ bins (-1) equalCounts (2,2) :=
  lower 10 data distinct observed

end Chambers.Pairs.Ten

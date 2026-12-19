import HingePierUniform261
import HingePierData261
import HingePierOpp261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open Ascend (Base fit LeastSide)
variable {x y r:ℝ}
open Offset (Raw)
variable {a w:Raw}

theorem Credit.two (h:Credit f m 3 s):Credit f m 2 s:=h.mono fun _ hj he ht=>
  (show (2:ℕ∞)≤3 by norm_num).trans (hj he ht)
theorem reject (hs:Strict a) (hh:Pinch a.make m z):False:=by
  obtain ⟨⟨w⟩,hB⟩:=roots hs hh.1 hh.credit
  have ht:0<w.change.scale:=inv_pos.mpr (mul_pos hB w.hs)
  have hm:0<determinant (Ascend.matrix w)*w.change.scale:=Corners.sign_frame w.hs w.change.nz rfl
  have hp:LeastSide w.params:=⟨div_pos w.hr w.hs,hs.1,hs.2.1,Ascend.least_strict w hs.1 hs.2.1 hs.2.2.1⟩
  have hc:=hh.advance ht (Ascend.push_model w) (pos_of_mul_pos_left hm ht.le)
  exact opposite hc.lost hp hc.credit.two
theorem bright:Ore.Bright:=by
  intro p hp hz
  obtain ⟨a,ha,m,z,hz⟩:=uniform hp hz
  exact reject ha hz
theorem weak_all:WeakAll:=by
  apply Ore.solves
  intro A B D W ho hi
  have hh:Weak (Ore.F A B D W):=⟨Ore.land.mpr ho,Ore.flat ..,hi⟩
  exact (le_or_gt (Ore.first A B D W) 0).elim (Ore.dim hh) (Ore.gleam bright _ _ _ _ hh)
theorem upper:Last.tally 2 1 3≤3:=weak_suffices weak_all

end Pier

end Chambers.Hinge

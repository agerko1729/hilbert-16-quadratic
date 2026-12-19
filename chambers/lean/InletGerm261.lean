import InletLane261
import SpokeGerm261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
open Node.Elliptic (Related Active)
theorem Double.localClass (h:Double k):Sct.localClass k:=h.traced.localClass h.rotor.base h.trace.le h.inf h.signed
theorem Double.germ (h:Double k):∃f,Related f k:=h.localClass.2
theorem Double.active (h:Double k):Active k:=h.localClass.1
theorem Double.wall (h:Related f k) {W:Set Coeff} (hW:IsPreconnected W)
    (hh:∀g∈W,Double g) (hk:k∈W) (hg:g∈W):Related f g:=
  Sct.wall h hW (fun _ hx=>(hh _ hx).localClass) hk hg

end Chambers.Sct.Inlet

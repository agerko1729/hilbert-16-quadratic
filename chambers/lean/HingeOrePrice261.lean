import HingeOreRaw261
import HingeOreSamples261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e q i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)
namespace Samples
variable {k:Bool}

open FourCycles.Focus.General (Quad factor twist phase)
def bid (k:Bool):Raw:=if k then ⟨-2/11,24/11,43/22,-64/121,-430/121,4377/2662,40/121⟩
  else ⟨-1/8,-81/56,23/32,243/32,-615/64,15757/512,945/128⟩
def pin (k:Bool):Plane:=if k then (-8/11,5/11) else (-27/16,35/8)
def osc (k:Bool):Quad:=if k then ⟨-2/11,0,1/2,0,1,8/11⟩ else ⟨-1/8,-135/16,-1/8,0,1,27/16⟩
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem eval (k:Bool):tar k 0 0=bid k ∧ tip k 0 0=pin k:=by
  cases k <;>simp [tar,tip,Rock.loose,Rock.offset,vel,hom,bid,pin,middle] <;>norm_num
theorem zero (k:Bool) (i j:ℝ):vel (tar k i j).make (tip k i j)=0:=by
  simpa only [act_zero,zero_add] using zero_push (pushes k i j) (holds k i j).1
theorem good (k:Bool):Price (tar k 0 0) (tip k 0 0):=by
  refine ⟨⟨?_,?_,zero ..⟩,?_⟩
  all_goals simp only [(eval k).1,(eval k).2];cases k <;>norm_num [Rock.Marina.Sharp,bid,pin,Rock.Reef.Zoom.A]
theorem oscillator (k:Bool):mode (field (bid k).make) (pin k)=osc k:=by
  cases k <;>simp [mode,FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,
    FourCycles.Focus.General.original,FourCycles.Focus.General.frame,FourCycles.Focus.General.back,
    FourCycles.Focus.General.R,FourCycles.Focus.General.K,FourCycles.Confinement.freq,
    field,FourCycles.Field.det,FourCycles.Poly.dx,FourCycles.Poly.dy,Raw.make,osc,bid,pin] <;>norm_num
theorem target_first (k:Bool):Hopf.first (tar k 0 0).make (tip k 0 0)=0:=by
  rw [(eval k).1,(eval k).2,Hopf.first,oscillator,FourCycles.Focus.General.D4_formula]
  cases k <;>norm_num [osc]
theorem target_second (k:Bool):0<Hopf.second (tar k 0 0).make (tip k 0 0):=by
  rw [(Hopf.higher_formula (target_first k)).1,(eval k).1,(eval k).2,oscillator]
  cases k <;>norm_num [osc,factor,twist,phase]

end Samples

end Ore

end Chambers.Hinge

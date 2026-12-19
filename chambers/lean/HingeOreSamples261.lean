import HingeOreSpark261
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

def sign (k:Bool):ℝ:=if k then 1 else -1
def ca (k:Bool):ℝ:=if k then 2 else 3/4
def cb (k:Bool) (i:ℝ):=if k then 5/4+i/2 else -5/14-i/2
def cd (k:Bool):ℝ:=if k then 5/2 else 15/14
def cw (k:Bool) (i:ℝ):=if k then 3/2-i else 1/4-i
def frame (k:Bool):Matrix2:=if k then ((-1/2,-1),(3,1/2)) else ((1/2,1),(-1/28,1/2))
def go (k:Bool) (i j:ℝ):Coeff:=![0,0,-1,0,ca k,-cb k i,0,1,j,1,-cd k,cw k i-1]
def middle (k:Bool) (i j:ℝ):Coeff:=if k then
  ![0,(12*j+8)/11,(-6*j-37)/11,(-4*i-2)/11,(4*i+24)/11,43/22-i/11,0,(2*j+5)/11,(-j-8)/11,0,1,0]
  else ![0,j/8+27/16,-j/16-197/224,7*i/2-1/8,-7*i/2-81/56,7*i/8+23/32,0,35/8-7*j/4,7*j/8-27/16,0,1,0]
def tar (k:Bool) (i j:ℝ):=Rock.loose (middle k i j)
def tip (k:Bool) (i j:ℝ):=Rock.offset (middle k i j)
theorem normal (k:Bool) (i:ℝ):go k i 0=F (ca k) (cb k i) (cd k) (cw k i):=rfl
theorem hot (k:Bool) (i j:ℝ):tr (go k i j) 0=j:=by simp [tr,go]
theorem holds (k:Bool) (i j:ℝ):Pinned (go k i j):=by simp [Pinned,vel,hom,go,pole]
theorem direct (k:Bool):0<determinant (frame k):=by cases k <;>norm_num [frame,determinant,wedge]
set_option maxHeartbeats 1050000 in
theorem between (k:Bool) (i j:ℝ):Pushes (frame k) 0 (go k i j) (middle k i j):=by
  apply Binest.push_vel (direct k).ne'
  intro z
  cases k <;>ext <;>simp [middle,frame,go,ca,cb,cd,cw,act,vel,hom] <;>ring
theorem pushes (k:Bool) (i j:ℝ):Pushes (frame k) (tip k i j) (go k i j) (tar k i j).make:=by
  have hb:Rock.Flat (middle k i j):=by cases k <;>simp [Rock.Flat,middle]
  apply Binest.push_vel (direct k).ne'
  intro z
  have hu:=(Rock.extract hb).forward (act (frame k) z)
  rw [act_id,act_id] at hu
  exact hu.trans (by simpa only [add_zero] using (between k i j).forward z)
theorem ground (k:Bool):Land (go k 0 0):=by
  rw [normal,land]
  cases k <;>constructor <;>norm_num [ca,cb,cd,cw,C,E]
theorem side (k:Bool) (hi:i∈Ioo 0 1):0<sign k*cb k i ∧ first (ca k) (cb k i) (cd k) (cw k i)<0:=by
  cases k <;>simp only [sign,ca,cb,cd,cw,first,T,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;>nlinarith [hi.1,hi.2]
theorem base_first (k:Bool):Hopf.first (go k 0 0) 0=0:=by rw [normal,focal];cases k <;>norm_num [first,ca,cb,cd,cw,T]
theorem base_second (k:Bool):0<Hopf.second (go k 0 0) 0:=by
  rw [(Hopf.higher_formula (base_first k)).1,normal,model]
  cases k <;>norm_num [FourCycles.Focus.General.factor,FourCycles.Focus.General.twist,FourCycles.Focus.General.phase,ca,cb,cd,cw]

end Samples

end Ore

end Chambers.Hinge

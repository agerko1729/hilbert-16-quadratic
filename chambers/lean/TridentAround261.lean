import TridentShort261
import TridentLine261
import WheelSafe261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles (Params Loop)
open ChamberFlightRadius (euclid)
open ChamberFlightPeriod (offset)
open Ascend.Basin (Area code form Patch Parcel)
variable {p:Params} {m:Plane} {r:ℝ}
open Chambers.Affine
open Wheel
open FourCycles.Oblique (NegativeFrame)
open Bautin (model)
variable (s:NegativeFrame p) (m:Plane)

def shift:= -act (frame s) m
def here (z:Plane):=act (frame s) z+shift s m
def around:=change Id2 (-(tilt s m)) (other s).make
theorem middle:here s m m=0:=add_neg_cancel _
theorem delta (z:Plane):here s m z=tilt s z-tilt s m:=by
  rw [←placed,←placed];unfold here shift;abel
theorem aroundV (z:Plane):vel (around s m) z=vel (other s).make (z+tilt s m):=by
  have hv:Pushes Id2 (-(tilt s m)) (other s).make (around s m):=
    change_spec _ _ _ (by norm_num [determinant,Id2,wedge])
  simpa [act_id] using hv.forward (z+tilt s m)
theorem placed2:Pushes (frame s) (shift s m) (model p) (around s m):=by
  apply Binest.push_vel (frame_pos s).ne'
  intro z;rw [←here,aroundV,delta,sub_add_cancel,←placed,(push s).forward]
def width:= -FourCycles.Oblique.c p s.r
theorem wd:0<width s:=neg_pos.mpr s.det
theorem level (z:Plane):wedge (act (frame s) z) (p.q,1)= -width s*z.2:=by
  change wedge ((FourCycles.Oblique.matrix p s.r).apply z) _ = _
  rw [FourCycles.Oblique.matrix_lin,FourCycles.Oblique.lin,negSign]
  unfold width wedge FourCycles.Oblique.c FourCycles.Params.k;ring
theorem lift_height (z:Plane):Line.ht (width s*m.2) p.q (here s m z)=width s*z.2:=by
  have hu:=level s z
  have hv:=level s m
  unfold wedge at hu hv
  unfold Line.ht here shift
  change width s*m.2-((act (frame s) z).1+ -(act (frame s) m).1)+
    p.q*((act (frame s) z).2+ -(act (frame s) m).2)=_
  linarith only [hu,hv]
theorem aboveRim {K:Set Plane} (hk:Guard (around s m) K) (h:Sound p m)
    {z:Plane} (hz:here s m z∈rim K):0<z.2:=by
  have hu:=placed2 s m
  have hh:Line.clear (around s m) K (width s*m.2) p.q:=by
    intro z _ hz
    obtain ⟨x,rfl⟩:=hu.conjugacy.map.surjective z
    change Line.ht _ _ (here s m x)=0 at hz
    rw [lift_height] at hz
    have hv: x.2=0:=(mul_eq_zero.mp hz).resolve_left (wd s).ne'
    change wedge (vel _ (act _ x+_)) _≠0
    rw [hu.forward,level,←Ascend.evalu,p.field_eval]
    change -width s*(x.1*x.2+p.A/(1+2*p.q))≠0
    rw [hv,mul_zero,zero_add]
    exact mul_ne_zero (neg_ne_zero.mpr (wd s).ne') (div_ne_zero h.pos.ne' h.bank.ne')
  have hv:=hh.support (mul_pos (wd s) h.up) hk _ (Guard.rim_closure hz)
  rw [lift_height] at hv
  exact pos_of_mul_pos_right hv (wd s).le
end Chambers.Trident
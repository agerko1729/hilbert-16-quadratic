import SurgeAngle261
import WashBay261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
open Wheel.Wash
variable {G:Set Plane}
theorem orient (h:0<m.2):0<(jac (F q C r) m).1.2:=by simpa [jac,flow] using h
theorem ray (he:vel (F q C r) m=0) (hy:0<m.2) {x:ℝ} (hx:0<x):
    0<((field (F q C r)).eval (FourCycles.launch m x)).2:=by
  have hq:=congrArg Prod.snd he
  rw [law] at hq
  change m.1*m.2+K r*clock q=0 at hq
  rw [field_eval,law]
  simp only [Q,FourCycles.launch,Prod.fst_add,Prod.snd_add,add_zero]
  nlinarith only [mul_pos hx hy,hq]
theorem twists (h:Clear q C u) (hq: -(1/2)<q) (ht:0<u.2) (hs:high q C u.2):
    Wheel.Turns (moved (F q C u.1) m (mat q C u))
      (recenter (F q C (move q C u)) (send q C u m)):=by
  have hm:=place (m:=m) (f:=F q C u.1) (direct h)
  intro v
  let z:=Affine.act (inv (mat q C u)) v
  have hj:Affine.act (mat q C u) z=v:=act_inv _ _ (direct h).ne'
  have he:Affine.act (mat q C u) (m+z)+ -Affine.act (mat q C u) m=v:=by rw [act_add,hj];abel
  have hv:=hm.forward (m+z)
  rw [he] at hv
  rw [hv,center_vel,←hj,←pushes,equation hq h]
  by_cases hz:vel (F q C u.1) (m+z)=0
  · left;simp [hz,act_zero]
  right
  rw [Wheel.wedge_scale₂]
  exact mul_pos (div_pos (sq_pos_of_pos h.height) (sq_pos_of_pos h.nz)) (wide h ht hs hz)
theorem bay (h:Clear q C u) (hq: -(1/2)<q) (ht:0<u.2) (hs:high q C u.2)
    (hg:m∈(field (F q C u.1)).good) (hy:0<m.2)
    (ho:(field (F q C u.1)).PeriodicOrbit G) (hp:FourCycles.Surrounds G m)
    (hn:send q C u m∈(field (F q C (move q C u))).good) (he:0<(send q C u m).2):
    Bay (field (F q C (move q C u))) (send q C u m) (Affine.act (mat q C u) '' circle m G):=by
  have hv:=twists (m:=m) h hq ht hs
  apply circle_bay (f:=F q C u.1) (g:=F q C (move q C u)) (M:=mat q C u) (n:=send q C u m) hg (orient (q:=q) (C:=C) (r:=u.1) hy) (direct h) ho hp hn (orient (q:=q) (C:=C) (r:=move q C u) he) _ hv
  exact fun _ hh=>ray ((field_eval ..).symm.trans hn.1) he hh
end Sweep
end Chambers.Rock.Surge
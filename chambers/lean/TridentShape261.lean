import TridentAround261
import TridentSpeed261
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

def markY:=(tilt s m).2
structure EdgeForm:Prop where
  shape:Sound p m
  weak:p.field.trace m≤0
  axis:s.v.g=0
  site:0<markY s m
variable {s m}
namespace EdgeForm
variable (h:EdgeForm s m)
include h
theorem eqs (z:Plane):(vel (other s).make z).1=s.v.q*z.1^2+(s.v.d+s.v.B*z.2)*z.1+s.v.C*z.2^2+s.v.e*z.2+s.v.j ∧
    (vel (other s).make z).2=z.1*z.2:=by
  rw [←field_eval,other,Ascend.spec_raw]
  simp only [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval,h.axis]
  constructor <;> ring
theorem mz:vel (other s).make (tilt s m)=0:=by
  rw [←placed,(push s).forward,←Ascend.evalu,h.shape.mark,act_zero]
theorem mt:tilt s m=(0,markY s m):=by
  have hh:=(h.eqs (tilt s m)).2
  rw [h.mz] at hh
  exact Prod.ext ((mul_eq_zero.mp hh.symm).resolve_right h.site.ne') rfl
theorem force:s.v.C*(markY s m)^2+s.v.e*markY s m+s.v.j=0:=by
  have hh:=(h.eqs (tilt s m)).1
  rw [h.mz,h.mt] at hh
  simpa using hh.symm
theorem slope:s.v.d+s.v.B*markY s m≤0:=by
  have hh:=FourCycles.Oblique.raw_trace p s.r s.det.ne m
  change s.v.field.trace (tilt s m)=_ at hh
  rw [h.mt] at hh
  simp [FourCycles.Field.trace,FourCycles.Poly.dx,FourCycles.Poly.dy,FourCycles.Perko.Chart.field] at hh
  rw [add_comm,hh];exact h.weak
def shapeAt:TridentBranch.Profile where
  a:= -s.v.q
  B:=s.v.B
  C:=s.v.C
  m:=markY s m
  M:= -s.v.d/s.v.B
  N:= -s.v.e/s.v.C-markY s m
  ap:=neg_pos.mpr (s.Qlow.trans (by norm_num))
  bp:=s.Bpos
  cp:=s.Cpos
  mp:=h.site
  mark:=(le_div_iff₀ (show 0<s.v.B from s.Bpos)).mpr (by linarith only [h.slope])
theorem rates (x:Plane):(vel (around s m) x).1=TridentBranch.velocity h.shapeAt x.1 (h.shapeAt.m+x.2) ∧
    (vel (around s m) x).2=x.1*(h.shapeAt.m+x.2):=by
  rw [aroundV,h.mt]
  obtain ⟨ha,hb⟩:=h.eqs (x+(0,markY s m))
  rw [ha,hb]
  change s.v.q*(x.1+0)^2+(s.v.d+s.v.B*(x.2+markY s m))*(x.1+0)+s.v.C*(x.2+markY s m)^2+
    s.v.e*(x.2+markY s m)+s.v.j=_ ∧ (x.1+0)*(x.2+markY s m)=_
  simp only [TridentBranch.velocity,shapeAt]
  constructor
  · have hj:s.v.B≠0:=s.Bpos.ne'
    have hk:s.v.C≠0:=s.Cpos.ne'
    field_simp
    linear_combination h.force
  ring
end EdgeForm
end Chambers.Trident
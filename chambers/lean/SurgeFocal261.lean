import SurgeRoots261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open Reef (mark)
open Reef.Zoom (Fit read)
open Reef.Base (run)
namespace Area
variable (h:Area q C r)
include h
abbrev atRoot (q C:ℝ) (r:Slice):=read (F q C r) (root q r)
theorem flat (hb:b r=0):tr (F q C r) (root q r)=0:=by
  rw [h.radial (h.seat.mpr hb) h.k];simp [root]
theorem eqTr (hb:b r=0):Reef.Base.t (atRoot q C r)=0:=by
  change tr _ _/_=0;rw [h.flat hb,zero_div]
theorem eqB:Reef.Base.b (atRoot q C r)= -K r*(1+2*q):=by
  change -1*K r/(- -clock q)=_
  simp [clock]
theorem eqC:Reef.Base.c (atRoot q C r)=C*(K r*(1+2*q))^2:=by
  change C*(K r/(- -clock q))^2=_
  simp [clock]
theorem eqHeight:Reef.Base.h (atRoot q C r)=det (F q C r) (root q r)*(1+2*q)^2:=by
  change det _ _/(- -clock q)^2=_
  simp [clock,inv_pow]
theorem bright (hb:b r=0):0<Reef.Base.h (atRoot q C r):=by
  rw [h.eqHeight];exact mul_pos (h.good hb) (sq_pos_of_pos h.T)
theorem turnRoot (hb:b r=0):
    Hopf.first (F q C r) (root q r)=K r*(1+2*q)^3*gap q C r/
      (Reef.Base.h (atRoot q C r)*Real.sqrt (Reef.Base.h (atRoot q C r))):=by
  let v:=atRoot q C r
  let d:=Reef.Base.h v
  let T:=1+2*q
  have he:Hopf.first (F q C r) (root q r)=Hopf.first (run v) mark:=
    ((h.fit (h.seat.mpr hb) h.k).focal (h.flat hb) (h.good hb)).1
  have hf:(T-K r*T)*(q*d+C*(K r*T)^2-K r*T+q-1)-T*d=K r*T^3*gap q C r:=by
    unfold d v
    rw [h.eqHeight,h.area hb]
    have ht:=h.T
    have he:1+q*2≠0:=by linarith only [h.lo]
    unfold gap L T lift
    field_simp;ring
  rw [he,run,show Reef.Base.a v=q from rfl]
  unfold v
  rw [h.eqB,h.eqC,h.eqTr hb,Reef.first (h.bright hb)]
  change ((T+ -K r*T)*(q+(C*(K r*T)^2+ -K r*T+q-1)/d)-T)/Real.sqrt d=
      K r*T^3*gap q C r/(d*Real.sqrt d)
  rw [←hf]
  have hd:0<d:=h.bright hb
  field_simp;ring
end Area
end Chambers.Rock.Surge
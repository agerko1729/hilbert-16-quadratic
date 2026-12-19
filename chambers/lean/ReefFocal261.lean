import ReefZoom261
import ReefKeep261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Zoom
open Chambers.Affine
variable {f:Coeff} {p:Raw} {m:Plane}
namespace Fit
open FourCycles.Focus.General (mode Quad)
variable (hl:Fit p m)
include hl
theorem mode_eq (ht:tr p.make m=0) (hd:0<det p.make m):
  mode (field p.make) m=mode (field (Base.run (read p.make m))) mark:=by
  have he:Base.t (read p.make m)=0:=by unfold Base.t read;rw [ht,zero_div]
  have he' :0<Base.h (read p.make m):=div_pos hd (sq_pos_of_pos hl.x)
  rw [Base.run,he,core he']
  let f:=field p.make
  let freq:=Real.sqrt (det p.make m)
  have ha:FourCycles.Focus.General.R f m= -H m/A m:=by
    unfold FourCycles.Focus.General.R
    have he:p.d+2*p.q*m.1+p.B*m.2=H m:=by simp [tr,Raw.make] at ht;unfold H;linarith only [ht]
    simp [f,field,Raw.make,FourCycles.Poly.dx,A,←he];ring
  have hb:FourCycles.Focus.General.K f m=freq/A m:=by
    unfold FourCycles.Focus.General.K FourCycles.Confinement.freq
    simp only [f,field_det]
    simp [freq,field,Raw.make,FourCycles.Poly.dx,A]
  have hc:FourCycles.Focus.General.original f=⟨p.q,p.B,p.C,0,1,0⟩:=rfl
  change mode f m=oscillator p.q (p.B*A m/H m) (p.C*(A m/H m)^2) (det p.make m/H m^2)
  simp only [mode,FourCycles.Focus.General.poly,FourCycles.Focus.General.frame,
    FourCycles.Focus.General.back,ha,hb,hc,FourCycles.Focus.General.wave,oscillator,
    Real.sqrt_div hd.le,Real.sqrt_sq hl.x.le]
  have hw:0<freq:=Real.sqrt_pos.mpr hd
  have hx:=hl.x
  have hy:=hl.y
  unfold freq at *
  generalize hj:Real.sqrt (det p.make m)=w at *
  have hh:w^2=det p.make m:=hj ▸ Real.sq_sqrt hd.le
  rw [←hh]
  congr 1 <;> (try dsimp) <;> field_simp <;> ring
theorem focal (ht:tr p.make m=0) (hd:0<det p.make m):
    Hopf.first p.make m=Hopf.first (Base.run (read p.make m)) mark ∧
    Hopf.second p.make m=Hopf.second (Base.run (read p.make m)) mark:=by
  unfold Hopf.first Hopf.second
  rw [hl.mode_eq ht hd]
  exact ⟨rfl,rfl⟩
end Fit
end Zoom
end Chambers.Rock.Reef
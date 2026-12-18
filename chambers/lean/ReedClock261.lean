import ReedRotor261

/-! The secant frame is a similarity in
    zero-trace oscillator coordinates. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open Chambers.Affine
namespace Rotate
open Focus.General
variable {r:View}
def Ω (r:View):=freq (field r.f) 0
def Z (r:View):=Focus.General.frame (field r.f) 0 r.u
theorem wave_mode (f:Coeff) (u:Plane):wave (mode (field f) 0) u=poly (field f) 0 u:=by
  ext <;> simp [mode,poly,wave,Focus.General.frame,Focus.General.back] <;>ring
theorem wave_raw (f:Coeff) (u:Plane):wave (original (field f)) u=hom f u 0:=by
  ext <;>simp [original,wave,hom,field]
theorem frame_scale (f:Coeff) (u:Plane) (t:ℝ):Focus.General.frame (field f) 0 (t • u)=t • Focus.General.frame (field f) 0 u:=by
  ext <;>simp [Focus.General.frame] <;>ring
theorem clock (_h:r.Valid):r.c=(Ω r)⁻¹:=by
  unfold View.c SecWeak.clock Ω freq
  rw [r.ratio,field_det]
theorem freq_sq (h:r.Valid):(Ω r)^2=r.f 1*r.f 8-r.f 2*r.f 7:=by
  rw [Ω,freq,field_det,Real.sq_sqrt h.sole.2.1.le];simp [det]
theorem frequency (h:r.Valid):0<Ω r:=by rw [Ω,freq,field_det];exact Real.sqrt_pos.mpr h.sole.2.1
theorem idle (he:tr r.f 0=0):r.speed=0:=by rw [View.speed,he,zero_div]
theorem pause (he:tr r.f 0=0):r.t=0:=by simp [View.t,idle he]
theorem identical (he:tr r.f 0=0):r.back=r.f:=by
  apply pair_inj
  funext x;rw [View.back,leftPair_spec,idle he,neg_zero,show View.shear 0=Id2 from rfl,act_id]
theorem scales (r:View):R (field r.f) 0= -r.f 1/r.f 7 ∧ K (field r.f) 0=Ω r/r.f 7:=by
  constructor
  · simp [R,field,Poly.dx]
  simp [K,Ω,field,Poly.dx]
theorem active (h:r.Valid):Z r≠0:=by
  apply ne_of_apply_ne Prod.snd
  change K (field r.f) 0*r.u.2≠0
  rw [(scales r).2];exact (mul_pos (div_pos (frequency h) h.mark) h.top).ne'
theorem frame_act (h:r.Valid) (he:tr r.f 0=0) (u:Plane):Focus.General.frame (field r.f) 0 (act r.J u)=mul (Z r) u:=by
  have h₁:=freq_sq h
  have h₂:r.f 8= -r.f 1:=by simp [tr] at he;linarith only [he]
  have h₃:r.J=(r.u,act (jac (r.c • r.f) 0) r.u):=by
    change (r.u,act (jac (r.c • r.back) 0) r.u)=_
    rw [identical he]
  rw [h₂] at h₁
  have hw:=(frequency h).ne'
  have hy:=h.mark.ne'
  ext <;>simp [Z,Focus.General.frame,h₃,act,clock h,jac,h₂,mul,(scales r).1,(scales r).2] <;>field_simp
  linear_combination u.2*r.u.2*h₁
theorem unframe (h:r.Valid) (u:Plane):Focus.General.back (field r.f) 0 (Focus.General.frame (field r.f) 0 u)=u:=by
  have he:K (field r.f) 0≠0:=(scales r).2.trans_ne (div_ne_zero (frequency h).ne' h.mark.ne')
  ext <;>simp only [Focus.General.back,Focus.General.frame] <;>field_simp
  ring
theorem secant (P:Base) (w:Plane):wave (mode (field P.W) 0) w=hom P.W w 0:=by
  rw [Base.W,SecWeak.modeS]
  ext <;>simp [wave,hom,SecWeak.S]
theorem correspond (h:r.Valid) (he:tr r.f 0=0) (w:Plane):
    wave (mode (field r.f) 0) (mul (Z r) w)=Ω r • mul (Z r) (wave (mode (field r.out.W) 0) w):=by
  have hi:=h.leading w
  rw [idle he,neg_zero,show View.shear 0=Id2 from rfl,act_id,clock h] at hi
  rw [wave_mode,poly,←frame_act h he,unframe h,wave_raw,secant,←frame_act h he,hi,frame_scale,
    smul_smul,mul_inv_cancel₀ (frequency h).ne',one_smul]
theorem first (h:r.Valid) (he:tr r.f 0=0):square (Z r)*Hopf.first r.f 0=(Ω r)^2*r.out.first:=by
  have hf:Hopf.first r.out.W 0=r.out.first:=by
    rw [Base.W,SecWeak.first];unfold Base.first SecWeak.ell;ring
  rw [←hf,Hopf.first,Hopf.first]
  linarith only [transfer (active h) (correspond h he)]
end Rotate
end Chambers.Sct.Jump.Reed

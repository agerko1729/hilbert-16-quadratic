import AscendValeProfile261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

namespace Scalar
variable {x y i : ℝ}

def J (p : Params) (y : ℝ) := y*d p y*speed p y
def Q (p : Params) (z : Plane) := z.1*z.2+p.A*p.t
def Phi (p : Params) (z : Plane) := -(Q p z)^2/z.2+d p z.2*Q p z+J p z.2
theorem Q_eval (p : Params) (z : Plane) : Q p z=(p.field.eval z).2 := by rw [p.field_eval];simp [Q,Params.t,div_eq_mul_inv]
theorem Phi_C {z : Plane} (hy : 0<z.2) : ContDiffAt ℝ 2 (Phi p) z := by
  unfold Phi Q J speed d;fun_prop (disch:=positivity)

variable (h : Mark p) (hq : 0<p.q) (hy : 0<y)
include h hq hy

set_option maxHeartbeats 1000000 in
theorem match_speed : p.h y*speed p y=p.R y := by
  have hk := h.k_pos
  have hb := h.bank
  rw [p.R_expand hy.ne',p.interpolate_j h.toArea.pos hb.ne',p.interpolate_e h.toArea.pos hb.ne',h.pole]
  unfold Params.h speed d g l m0 Params.γ Params.θ Params.t
  field_simp
  unfold Params.k;ring

theorem d_D : HasDerivAt (d p) ((p.h y+p.q*d p y)/y) y := by
  have hk := h.k_pos
  have hd := (((hasDerivAt_id' y).const_mul (g p)).add_const (l p)).add
    ((hasDerivAt_const y (m0 p)).div (hasDerivAt_id' y) hy.ne')
  convert hd using 1 <;> first | rfl | (unfold d g l m0 Params.h;field_simp;unfold Params.k;ring)

theorem speed_D : HasDerivAt (speed p) (-p.γ*((p.h y+p.q*d p y)/y)+p.θ-p.β/(1+y)^2) y := by
  have hd := (((d_D h hq hy).const_mul (-p.γ)).add ((hasDerivAt_id' y).const_mul p.θ)).sub
    (((hasDerivAt_id' y).const_mul p.β).div ((hasDerivAt_id' y).const_add 1) (add_pos zero_lt_one hy).ne')
  convert hd using 1 <;> first | rfl | ring

theorem J_D : HasDerivAt (J p) ((1+2*p.q)/y*J p y+2*p.R y+T p y) y := by
  have hd := ((hasDerivAt_id' y).mul (d_D h hq hy)).mul (speed_D h hq hy)
  rw [←match_speed h hq hy,relation h hq hy]
  convert hd using 1 <;> first | rfl | (simp only [J,speed,Pi.mul_apply,Params.k];field_simp;ring)

theorem null (he : p.A<y) (hz : p.R y=0) : Phi p (p.xNull y,y)=0 := by
  have hh : 0<p.h y := by unfold Params.h;positivity
  have hv := (mul_eq_zero.mp ((match_speed h hq hy).trans hz)).resolve_left hh.ne'
  have hq' : Q p (p.xNull y,y)=0 := by rw [Q_eval,p.field_nullcline hy.ne']
  simp [Phi,J,hq',hv]

end Scalar
end Chambers.Ascend.Basin.Vale

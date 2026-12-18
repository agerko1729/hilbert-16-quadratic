import DuplexMoment261

/-! Radial flux in the projective secant chart. The scalar
potential remains continuous where the original plane goes
to infinity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dual
open Moment
structure Weight where
  a : ℝ
  b : ℝ
  c : ℝ
  m : ℝ
  sec : 1<a
  pos : b*(a-2*c)<0
  sharp : c< -a
  pole : 1+a*m ≠ 0

namespace Weight
variable (w : Weight) {x : ℝ}
def n := -3-2*w.c/w.a
def H := 1+w.a*w.m
def sign := -w.b*(w.a-2*w.c)
def dist (x : ℝ) := (1+w.a*x)/w.H
def mass (x : ℝ) := w.sign*K w.n (w.dist x)
def A (x : ℝ) := w.H/w.a^3*((w.a-1)*w.H^2*stem w.n 2 (w.dist x)
    +(2-w.a)*w.H*stem w.n 1 (w.dist x)-stem w.n 0 (w.dist x))
def B (x : ℝ) := w.H*(w.dist x)^(w.n+1)
def C (x : ℝ) := w.b*w.B x+(w.H*w.sign/w.a)*E w.n (w.dist x)
def value (z : Plane) := w.A z.1+w.B z.1*z.2^2/2+w.C z.1*z.2^3/3
theorem nonz : w.a≠0 := (zero_lt_one.trans w.sec).ne'
theorem nz : w.H≠0 := w.pole
theorem active : -1<w.n := by
  have h : 2*w.c/w.a< -2 := (div_lt_iff₀ (zero_lt_one.trans w.sec)).mpr (by linarith only [w.sharp])
  unfold n;linarith only [h]
theorem clear (hx : 0≤w.dist x) : 0<w.mass x :=
  mul_pos (by unfold sign;linarith only [w.pos]) (positive w.active hx)
theorem cont : Continuous w.value := by
  have hd : Continuous w.dist := by unfold dist;fun_prop
  have h (j) : Continuous (fun x => stem w.n j (w.dist x)) := (Moment.cont w.active j).comp hd
  have ha : Continuous w.A := continuous_const.mul
    (((continuous_const.mul (h 2)).add (continuous_const.mul (h 1))).sub (h 0))
  have hb : Continuous w.B := continuous_const.mul
    ((Real.continuous_rpow_const (show 0≤w.n+1 by linarith only [w.active])).comp hd)
  have hc : Continuous w.C := (continuous_const.mul hb).add
    (continuous_const.mul ((extended w.active).comp hd))
  unfold value;fun_prop
theorem slope : HasDerivAt w.dist (w.a/w.H) x := by
  apply ((((hasDerivAt_id x).const_mul w.a).const_add 1).div_const w.H).congr_deriv
  simp
theorem length (x : ℝ) : w.H*w.dist x=1+w.a*x := by
  unfold dist;field_simp [w.nz]
theorem step (x : ℝ) : w.H/w.a*(w.dist x-1)=x-w.m := by
  field_simp [w.nonz]
  have hx : w.H = 1+w.a*w.m := rfl
  linear_combination w.length x - hx
theorem unfold_c (x : ℝ) : w.C x=w.b*w.B x+(x-w.m)*w.mass x := by
  rw [←w.step x]
  unfold C E mass
  ring
theorem unfold_b (hx : 0<w.dist x) : w.B x=(1+w.a*x)*(w.dist x)^w.n := by
  rw [B,Real.rpow_add hx,Real.rpow_one,←w.length x]
  ring

theorem ar (hx : 0<w.dist x) :
    HasDerivAt w.A ((w.dist x)^w.n*(x+(w.a-1)*x^2)) x := by
  let h (j : ℕ) := (stem_rate w.active j hx).comp x w.slope
  apply (((((h 2).const_mul ((w.a-1)*w.H^2)).add ((h 1).const_mul ((2-w.a)*w.H))).sub
    (h 0)).const_mul (w.H/w.a^3)).congr_deriv
  have he : (w.a-1)*w.H^2*w.dist x^2+(2-w.a)*w.H*w.dist x-1=w.a^2*(x+(w.a-1)*x^2) := by
    linear_combination ((w.a-1)*(w.H*w.dist x+1+w.a*x)+(2-w.a))*w.length x
  field_simp [w.nonz,w.nz]
  linear_combination he

theorem br (hx : 0<w.dist x) :
    HasDerivAt w.B (-(2*(w.c+w.a))*(w.dist x)^w.n) x := by
  have h := (Real.hasDerivAt_rpow_const (p:=w.n+1) (.inl hx.ne')).comp x w.slope
  apply (h.const_mul w.H).congr_deriv
  rw [add_sub_cancel_right]
  unfold n;field_simp [w.nonz,w.nz];ring

theorem cr (hx : 0<w.dist x) :
    HasDerivAt w.C (-3*(w.a*w.b*(w.dist x)^w.n+w.mass x)) x := by
  have h := (driven w.active hx).comp x w.slope
  apply (((w.br hx).const_mul w.b).add (h.const_mul (w.H*w.sign/w.a))).congr_deriv
  unfold mass sign;field_simp [w.nonz,w.nz];ring

end Weight
end Chambers.Dual

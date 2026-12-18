import RichPass261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich.Axis
open Chambers.Affine
structure Point where
  p:ℝ
  B:ℝ
  C:ℝ
  o:ℝ
  hp:0<p
  hb:0<B
  hc:C<0
  ho:o<0
namespace Point
variable (q:Point)
def f : Coeff := ![q.C*q.o,-q.B,-q.C*(1+q.o),-q.p,q.B,q.C,0,0,0,0,1,0]
def law (u:Plane):= -q.p*u.1^2+(u.2-1)*(q.B*u.1+q.C*(u.2-q.o))
theorem rate (u:Plane) : vel q.f u=(q.law u,u.1*u.2) := by ext <;>simp [f,vel,hom,law] <;>ring
theorem damp : Dissipation.Form q.f := by
  refine ⟨fun u=>?_,?_⟩
  · rw [rate];simp [f]
  simpa [f] using q.hp
def k:= q.B/(-q.C*(1-q.o))
theorem kpos : 0<q.k := div_pos q.hb (mul_pos (neg_pos.mpr q.hc) (by linarith only [q.ho]))
def force (y:ℝ):= -q.C*y^q.p*(y-q.o)
theorem at_one : q.k*q.force 1=q.B := by
  unfold k force;rw [Real.one_rpow,mul_one,div_mul_cancel₀]
  exact (mul_pos (neg_pos.mpr q.hc) (by linarith only [q.ho])).ne'
theorem grow {x y:ℝ} (hx:0<x) (hxy:x<y) : q.force x<q.force y := by
  unfold force
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxy.le q.hp.le) (neg_nonneg.mpr q.hc.le))
    (sub_nonneg.mpr (q.ho.trans hx).le))
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) (mul_pos (neg_pos.mpr q.hc) (Real.rpow_pos_of_pos (hx.trans hxy) _)))
theorem sign {y:ℝ} (hy:0<y) (hn:y≠1) : 0<(y-1)*(q.k*q.force y-q.B) := by
  rw [←q.at_one]
  rcases lt_or_gt_of_ne hn with he|he
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr he) (sub_neg.mpr (mul_lt_mul_of_pos_left (q.grow hy he) q.kpos))
  exact mul_pos (sub_pos.mpr he) (sub_pos.mpr (mul_lt_mul_of_pos_left (q.grow zero_lt_one he) q.kpos))
def z (u:Plane):= u.2^q.p*u.1
def a:=q.o/(2*q.p)
def b:= -(1+q.o)/(2*q.p+1)
def c:= 1/(2*q.p+2)
def T (y:ℝ):= (y^q.p)^2*(q.a+q.b*y+q.c*y^2)
def A (u:Plane):= q.k*q.z u+q.k^2*q.C*q.T u.2
def energy (u:Plane):=(1-q.k*q.z u)*Real.exp (q.A u)-1
theorem cue : Continuous q.energy := by
  have h:Continuous (fun u:Plane=>u.2^q.p):= (Real.continuous_rpow_const q.hp.le).comp continuous_snd
  unfold energy A T z;fun_prop
theorem axis (u:Plane) (hu:u.2=0) : q.energy u=0 := by
  simp [energy,A,T,z,hu,Real.zero_rpow q.hp.ne']
theorem rules : 2*q.p*q.a=q.o ∧ (2*q.p+1)*q.b= -(1+q.o) ∧ (2*q.p+2)*q.c=1 := by
  have hp:=q.hp
  unfold a b c;constructor
  · field_simp
  constructor <;>field_simp
end Point
end Chambers.Sct.Rich.Axis
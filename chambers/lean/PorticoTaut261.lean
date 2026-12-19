import PorticoSky261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {M:Matrix2} {m:Plane} {s:ℝ} {u:Data}
def Taut (f:Coeff) (m:Plane):=∀v:Plane,v≠0→ang f v=0→wedge v (hom f (act (jac f m) v) 0)≠0
lemma Taut.push (h:Taut f m) (hk:Pushes M w f g):Taut g (act M m+w):=by
  intro v hn hd
  let u:=act (inv M) v
  have he:act M u=v:=act_inv M v hk.nonsingular
  have hu:u≠0:=fun h=>hn (by rw [←he,h,act_zero])
  rw [←he,hk.angular,mul_eq_zero] at hd
  rw [←he,Hinge.Pier.derivative hk,hk.boundary,act_wedge]
  exact mul_ne_zero hk.nonsingular (h _ hu (hd.resolve_left hk.nonsingular))
lemma Taut.scale (h:Taut f m) (hs:s≠0):Taut (s • f) m:=by
  intro v hn hd
  unfold ang at hd;rw [smul_hom] at hd
  have hv:ang f v=0:=by apply mul_left_cancel₀ hs;simp [-mul_eq_zero,ang] at hd ⊢;linear_combination hd
  rw [Hinge.Pier.jac_smul,smul_hom,Axes.hom_scale,wedge_scale₂,wedge_scale₂]
  exact mul_ne_zero hs (mul_ne_zero (pow_ne_zero 2 hs) (h _ hn hv))
lemma Taut.g_ne {a:Offset.Raw} (h:Taut a.make m) (hz:vel a.make m=0) (ht:tr a.make m=0) (hy:0<m.2):a.g≠0:=by
  intro hn
  have hx:=congrArg Prod.snd hz
  simp [vel,hom,Offset.Raw.make,hy.ne',hn] at hx
  have he:act (jac a.make m) (1,0)=(0,m.2):=by
    simp [jac,act,Offset.Raw.make,hx,tr] at ht ⊢;linarith only [ht]
  apply h (1,0) (by simp) (by simp [ang,hom,Offset.Raw.make])
  rw [he];simp [hom,wedge,Offset.Raw.make]
lemma pivot : act (jac (Data.model u) 0) v=perp v:=by simp [act,jac,Data.model,perp]
lemma Data.taut (h:Data.Open u) (hs:Data.score u≠0) (hh:¬Blank (Data.model u)):Taut (Data.model u) 0:=by
  obtain ⟨K,hg,hk⟩:=anchored (Data.home h) Data.rot hh
  intro v hn hd;rw [pivot];exact Rotor.uncut hn hd h hg hk hs
lemma Data.tight (hs:Data.score u=0) (ha:Data.a u≠0) (hh:Data.signal u 0≠0):Taut (Data.model u) 0:=by
  intro v hn hd he
  rw [pivot] at he
  have ht:Data.signal u 0 * v.1 *Affine.sq v=0:=by
    simp [-mul_eq_zero,ang,hom,wedge,perp,Data.model,Data.signal,Data.score,Affine.sq] at hd he hs ⊢
    linear_combination -hd-he-v.2*(v.1^2+v.2^2)*hs
  have hv:v.1=0:=(mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (sq_pos hn).ne')).resolve_left hh
  have hw:v.2≠0:=fun hw=>hn (Prod.ext hv hw)
  simp [wedge,hom,perp,Data.model,hv,hw,ha] at he
lemma meter_scale' (f:Coeff) (m v:Plane) (s:ℝ):Hinge.Pier.meter (s • f) m v=s^5*Hinge.Pier.meter f m v:=by
  have he:Hinge.Pier.space (s • f) m v=s^4 • Hinge.Pier.space f m v:=by
    unfold Hinge.Pier.space
    rw [smul_det,smul_hom,smul_hom,Hinge.Pier.jac_smul,Hinge.Pier.jac_smul,Axes.hom_scale]
    rw [show (s^2*det f m) • s • hom f v 0+s • s^2 • hom f (act (jac f m) v) 0=
      s^3 • (det f m • hom f v 0+hom f (act (jac f m) v) 0) by module,act_scale,smul_smul]
    congr 1;ring
  unfold Hinge.Pier.meter;rw [he,smul_tr,smul_tr];simp [tr];ring
end Chambers.Portico

import TraceWall261

/-! Independent polynomial trace detuning, fixing the two
zeros. No choice of a frame is involved. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.TraceWall
open Chambers.Affine

def build (d e x y a b : ℝ) : Coeff :=
  let u := y*a-x*b
  let v := d*(x^2+y^2)-(e-d)*(a*x+b*y)
  let p := (e-d)*x
  let q := (e-d)*y
  ![-y*u*v,-y*(u*p-y*v),-y*(u*q+x*v),y^2*p,-y*(x*p-y*q),-y*x*q,
     x*u*v,x*(u*p-y*v),x*(u*q+x*v),-x*y*p,x*(x*p-y*q),x^2*q]
def force (d e : ℝ) (p q : Plane) := build d e (q.1-p.1) (q.2-p.2) p.1 p.2
def tilt (d e t : ℝ) (v : S) : S := (v.1+t • force d e v.2.1 v.2.2,v.2)

theorem zero (d e : ℝ) (v : S) : tilt d e 0 v=v := by simp [tilt]
theorem continuous_force (d e : ℝ) : Continuous (fun u : Plane × Plane => force d e u.1 u.2) := by
  apply continuous_pi;intro i
  fin_cases i <;> simp [force,build] <;> fun_prop
theorem continuous_tilt (d e : ℝ) : Continuous (fun z : ℝ × S => tilt d e z.1 z.2) :=
  ((continuous_snd.fst).add (continuous_fst.smul ((continuous_force d e).comp continuous_snd.snd))).prodMk
    continuous_snd.snd
theorem tilt_at (d e : ℝ) (v : S) : Continuous (fun t => (tilt d e t v).1) :=
  ((continuous_tilt d e).comp (continuous_id.prodMk continuous_const)).fst

variable (f : Coeff) (d e t : ℝ) (p q : Plane)
set_option maxHeartbeats 1500000 in
theorem at_mark :
    vel (f+t • force d e p q) p=vel f p ∧ vel (f+t • force d e p q) q=vel f q := by
  constructor <;> ext <;> simp [force,build,vel,hom] <;> ring
set_option maxHeartbeats 1000000 in
theorem traces :
    tr (f+t • force d e p q) p=tr f p+d*t*Affine.sq (q-p)^2 ∧ tr (f+t • force d e p q) q=tr f q+e*t*Affine.sq (q-p)^2 := by
  constructor <;> simp [force,build,tr,Affine.sq] <;> ring

variable {f d e t p q}
theorem Wall.signs (h : Wall f p q d e) (ht : 0<t) :
    0 < d*tr (f+t • force d e p q) p ∧ 0 < e*tr (f+t • force d e p q) q := by
  have hs := mul_pos ht (sq_pos_of_pos (sq_pos (sub_ne_zero.mpr h.distinct.symm)))
  obtain ⟨ha,hb⟩ := traces f d e t p q
  rw [ha,hb]
  exact ⟨by linarith only [h.first.sign,mul_pos (sq_pos_of_ne_zero h.first.ne) hs],
    by linarith only [h.other.sign,mul_pos (sq_pos_of_ne_zero h.other.ne) hs]⟩
theorem Wall.strict (h : Wall f p q d e) (ht : 0<t) : strict (tilt d e t (f,p,q)) :=
  ⟨(at_mark f d e t p q).1.trans h.first.zero,(at_mark f d e t p q).2.trans h.other.zero,
    right_ne_zero_of_mul (h.signs ht).1.ne',right_ne_zero_of_mul (h.signs ht).2.ne'⟩
end Chambers.TraceWall

import SctResidue261

/-! Pressure at a marked weak equilibrium in the
    positive rectangular chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open FourCycles (Params)
variable {c : RChart} {p : Params} {u : Plane}

structure Center (c : RChart) (u : Plane) : Prop where
  zero : c.field.eval u=0
  trace : c.field.trace u=0
  det : c.field.det u=1
  pos : 0<u.2

namespace Center
variable (h : Center c u)
include h
theorem linear : (1+2*c.q)*u.1+c.d+c.B*u.2=0 := by
  have he:=h.trace;simp [FourCycles.Perko.Chart.field,FourCycles.Field.trace,
    FourCycles.Poly.dx,FourCycles.Poly.dy] at he
  linarith only [he]
theorem curve : u.1*u.2+c.g=0 := by
  simpa [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval,add_comm] using congrArg Prod.snd h.zero
theorem eq_j : c.j=(1+c.q)*u.1^2-c.C*u.2^2-c.e*u.2 := by
  have he:=congrArg Prod.fst h.zero
  simp [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval] at he
  linear_combination he-u.1*h.linear
theorem eq_e : c.e= -(1+u.1^2)/u.2-c.B*u.1-2*c.C*u.2 := by
  have he:=h.det
  simp [FourCycles.Perko.Chart.field,FourCycles.Field.det,FourCycles.Poly.dx,FourCycles.Poly.dy] at he
  field_simp [h.pos.ne']
  linear_combination u.1*h.linear-he

theorem root (w : c.Roots) : u.2=w.r ∧ u.1= -c.B*w.s/(1+2*c.q) := by
  have he : c.B*(u.2+w.s)*(u.2-w.r)=0 := by
    linear_combination u.2*h.linear-(1+2*c.q)*h.curve+w.prod-u.2*w.sum
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero w.B_ne (add_pos h.pos w.hs).ne'))
  refine ⟨hy,(eq_div_iff w.P_ne).mpr ?_⟩
  linear_combination h.linear-w.sum-c.B*hy
end Center

def shiftScore (q C x y A : ℝ) :=
  (1+A)*(y^2*C+x^2*((1+2*q)*A+q-1))-(1-q*(1+A))

set_option maxHeartbeats 3000000 in
private theorem pressure_id {q C B r s e j x : ℝ} (hq : 0<q) (hk : q<1) (hb : B≠0)
    (hr : 0<r) (hs : 0<s)
    (hx : x= -B*s/(1+2*q)) (he : e= -(1+x^2)/r-B*x-2*C*r) (hj : j=(1+q)*x^2-C*r^2-e*r) :
    let p : Params := ⟨q,C/B^2,r/s,e/(B^2*s),j/(B*s)^2⟩
    pressure p * B^2 * (1-q) * (1+r/s)^2 * r^2=(r/s)*shiftScore q C x r (r/s) := by
  have hv : 1-q≠0 := (sub_pos.mpr hk).ne'
  simp only [pressure,Params.θ,Params.β,Params.f,Params.k,Params.p,Params.R,Params.xNull,shiftScore]
  rw [hj,he,hx]
  field_simp
  ring

theorem Center.weight (h : Center c u) (v : Range c) (w : c.Roots) :
    pressure w.params * c.B^2*(1-c.q)*(1+w.params.A)^2*u.2^2 =
      w.params.A*shiftScore c.q c.C u.1 u.2 w.params.A := by
  obtain ⟨hy,hx⟩ := h.root w
  rw [hy]
  exact pressure_id v.pos v.small w.B_ne w.hr w.hs hx (by rw [←hy];exact h.eq_e) (by rw [←hy];exact h.eq_j)
end Chambers.Sct

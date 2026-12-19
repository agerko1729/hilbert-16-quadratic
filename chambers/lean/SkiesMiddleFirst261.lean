import SkiesMiddleRadius261

/-! The first focus coefficient at the middle root, with
its denominators cleared by the product of the three gaps. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Tests Trine
open Offset (Raw)
open FourCycles.Focus.General (D4_formula mode R K)

theorem osc_eval {b : Raw} {m : Plane} {x P R S : ℝ}
    (ht : tr b.make m=0) (hd : 0<det b.make m) (hy : m.2 ≠ 0)
    (hm : m.1/m.2= -x^2)
    (hv : det b.make m/m.2^2=b.q*x*(x+P)*(x+R)*(x+S))
    (hb : b.B=(b.q+1)*x^2+b.q*(P+R+S)*x)
    (hc : b.C= -b.q*x*P*R*S) : (Real.sqrt (det b.make m)/m.2)^3*Hopf.first b.make m =
      b.q*x*((b.B+(2*b.q+1)*x^2)*((b.q-1)*((x+P)*(x+R)*(x+S))+
        x*((x+P)*(x+R)+(x+R)*(x+S)+(x+P)*(x+S)))-
        (2*b.q+1)*x^2*((x+P)*(x+R)*(x+S))) := by
  let k := b.q
  let A := x+P
  let B := x+R
  let C := x+S
  let D := A*B+B*C+A*C
  let N := k*x*(A+B+C)+2*x^2
  let v := Real.sqrt (det b.make m)/m.2
  have vk : v^2=k*x*A*B*C := by unfold v;rw [div_pow,Real.sq_sqrt hd.le];exact hv
  have hn : v ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hd).ne' hy
  have he : v^3*Hopf.first b.make m=(k-1)*N*v^2 + k*x^2*(N*D-(2*k+1)*x*A*B*C) := by
    rw [Hopf.first,modal ht hd hy,D4_formula]
    simp only [model,hm,show Real.sqrt (det b.make m)/m.2=v from rfl]
    have h₁ : b.B+(2*b.q+1)*x^2 = N := by rw [hb];unfold N A B C k;ring
    have h₂ : (b.q-1)*x^4+b.B*x^2+b.C = k*x^2*D-v^2 := by
      rw [vk,hb,hc];unfold D A B C k;ring
    rw [show (b.q-1)*(-x^2)^2-b.B*(-x^2)+b.C=k*x^2*D-v^2 by linarith only [h₂],
      show b.B+(1-2*b.q)*(-x^2)=N-2*x^2 by linarith only [h₁]]
    change _=_
    field_simp
    unfold k at vk ⊢
    linear_combination -(2*b.q+1)*x^2*vk
  rw [show Real.sqrt (det b.make m)/m.2=v from rfl,he,vk,hb]
  unfold N D A B C k;ring

theorem shifted_mode (b : Raw) (m : Plane) :
    Hopf.first (recenter b m) 0=Hopf.first b.make m := by
  have hd : det (recenter b m) 0=det b.make m := by
    simp [det,recenter,Raw.make];ring
  have hr : R (field (recenter b m)) 0=R (field b.make) m := by
    simp [R,field,FourCycles.Poly.dx,recenter,Raw.make]
  have hk : K (field (recenter b m)) 0=K (field b.make) m := by
    simp only [K,FourCycles.Confinement.freq,field_det,hd]
    simp [field,FourCycles.Poly.dx,recenter,Raw.make]
  unfold Hopf.first
  apply congrArg (fun a=>8*FourCycles.Focus.General.D4 a)
  unfold mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,
    FourCycles.Focus.General.back,FourCycles.Focus.General.frame,hr,hk]
  simp [FourCycles.Focus.General.original,field,recenter,Raw.make]

def span (w : Data) := (w.C+w.v)*(w.A-w.C)*(w.B-w.C)
def balance (w : Data) := (w.k-1)*span w+w.C*((w.A-w.C)*(w.B-w.C)-(w.C+w.v)*(w.A+w.B-2*w.C))
def ell (w : Data) := (w.C-split w)*balance w-w.C*span w
def weight (w : Data) := (Real.sqrt (det w.f w.q)/w.q.2)^3
variable {w : Data} (h : w.Roots)
include h
theorem weight_pos : 0<weight w := pow_pos (div_pos (Real.sqrt_pos.mpr h.marked.2.1.2) (center_level h)) 3
theorem span_pos : 0<span w := mul_pos (mul_pos (add_pos h.hC h.v) (sub_pos.mpr (h.hB.trans h.hA))) (sub_pos.mpr h.hB)
theorem first_core : Hopf.first (core w) 0=Hopf.first w.f w.q := by rw [core,shifted_mode,h.orig_id]
theorem first_eval (ht : tr w.f w.q=0) :
    weight w*Hopf.first w.f w.q=rise w*w.k*w.C^2*ell w := by
  have hd := h.marked.2.1.2
  have hy := center_level h
  have he := @osc_eval w.original w.q w.C w.v (-w.A) (-w.B)
  rw [h.orig_id,show w.original.q=w.k from h.k_id,show w.original.B=w.m from h.shear,
    show w.original.C= -w.k*w.A*w.B*w.C*w.v from h.end_id] at he
  have hm : w.q.1/w.q.2= -w.C^2 := by rw [w.zenith];simp [pow_two]
  have hv : det w.f w.q/w.q.2^2=w.k*w.C*(w.C+w.v)*(w.C+ -w.A)*(w.C+ -w.B) := by
    rw [show w.q.2=1/w.C from congrArg Prod.snd w.zenith,one_div,inv_pow,div_inv_eq_mul]
    have hh := h.dq;unfold Data.shapeQ at hh;linarith only [hh]
  have hh := h.tq
  rw [ht,mul_zero] at hh
  have hj : w.m=(w.k+1)*w.C^2+w.k*(w.v+ -w.A+ -w.B)*w.C := by
    unfold Data.U₁ Data.m Data.N at *;linarith only [hh]
  rw [trace_id h] at hh
  have hx : w.m= -rise w*w.C*split w := by linarith only [hh]
  rw [weight,he ht hd hy.ne' hm hv hj (by ring),hx]
  unfold ell balance span rise
  ring
theorem first_mul (ht : tr w.f w.q=0) : ∃u:ℝ,0<u ∧ Hopf.first w.f w.q=u*ell w := by
  refine ⟨rise w*w.k*w.C^2/weight w,div_pos (mul_pos (mul_pos (rise_pos h) h.posK) (sq_pos_of_pos h.hC)) (weight_pos h),?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (weight_pos h).ne',mul_comm]
  exact first_eval h ht
end Chambers.Skies.Median
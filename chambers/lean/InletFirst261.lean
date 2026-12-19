import InletUpper261

/-! Exact first Lyapunov coefficient on the weak sheet. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def ω:=Real.sqrt a.Δ
def P:=1+2*a.q
def V:=1/(1-a.u)+1/(1-a.v)+1/(1-a.w)-1
def Z:=a.P+a.B
def sign:=a.Z*(a.V+a.q)-a.P
namespace Valid
variable {a} (h:a.Valid)
include h
open FourCycles.Focus.General (mode original poly wave back K R)
open FourCycles.Confinement (freq)
theorem frequency:0<a.ω:=Real.sqrt_pos.mpr h.pos
theorem sqω:a.ω^2=a.Δ:=Real.sq_sqrt h.pos.le
theorem modal:mode (field (a.F 0)) 0=⟨a.q,(2*a.q+a.B-1)/a.ω,(a.q+a.B+a.C-1)/a.ω^2,0,1,1/a.ω⟩:=by
  let f:=field (a.F 0)
  have hh:freq f 0=a.ω:=by rw [freq,field_det,(a.mark 0).2.2];rfl
  have hr:R f 0= -1:=by simp [R,f,field,F,FourCycles.Poly.dx]
  have hb:FourCycles.Focus.General.K f 0=a.ω:=by
    rw [FourCycles.Focus.General.K,hh];simp [f,field,F,FourCycles.Poly.dx]
  change mode f 0=_
  unfold mode
  simp only [poly,wave,back,FourCycles.Focus.General.frame,hr,hb]
  simp [original,f,field,F]
  field_simp [h.frequency.ne'];ring_nf;simp
theorem sum_val:a.q+a.B+a.C-1=a.Δ*a.V:=by
  obtain ⟨hx,hy,hz⟩:=h.one
  unfold B C Δ V
  field_simp [sub_ne_zero.mpr hx.symm,sub_ne_zero.mpr hy.symm,sub_ne_zero.mpr hz.symm];ring
theorem first:Hopf.first (a.F 0) 0*a.ω=a.sign:=by
  rw [Hopf.first,h.modal,FourCycles.Focus.General.D4_formula,h.sum_val,←h.sqω]
  unfold sign Z P
  dsimp
  field_simp [h.frequency.ne'];ring
theorem attracts (hs:a.sign<0):Hopf.first (a.F 0) 0<0:=neg_of_mul_neg_left (h.first.trans_lt hs) h.frequency.le
theorem repels (hs:0<a.sign):0<Hopf.first (a.F 0) 0:=pos_of_mul_pos_left (hs.trans_eq h.first.symm) h.frequency.le
theorem leading:0<a.P:=by unfold P;linarith only [h.1.1]
end Valid
end Sheet

end Chambers.Sct.Inlet

import HoldCurve261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (w L X D Box)
open Glide (K)
variable {P:Base} {r:ℝ} (B:Plane)
def unit (P:Base) := P.a*(K P)^2-P.d*P.h*K P+P.b*P.d^2
def slopeU (P:Base) (B:Plane) :=
    -2*B.1*(K P)^2-(P.h+3*P.d*B.2)*K P+B.1*P.d^2+2*P.b*P.d
theorem unit_eq (hd:P.d≠0):unit P=P.d^2*meter P:=by
  unfold unit meter Rich.R X;field_simp
theorem rateA:HasDerivAt (fun t=>(curve P r B t).a) (-2*B.1) 0:=ramp_rate _ _
theorem rateB:HasDerivAt (fun t=>(curve P r B t).b) B.1 0:=ramp_rate _ _
theorem rateD:HasDerivAt (fun t=>(curve P r B t).d) 1 0:=ramp_rate _ _
theorem rateR:HasDerivAt (fun t=>(ride P r B t).2) (rho P r B) 0:=ramp_rate _ _
variable (h:Box P r)
include h
theorem rate_first:HasDerivAt (fun t=>(curve P r B t).first) (gain P B) 0:=by
  simp only [Glide.ell,Glide.c,fixed]
  have ha:=rateA (P:=P) (r:=r) B
  have hb:=rateB (P:=P) (r:=r) B
  have hd:=rateD (P:=P) (r:=r) B
  have hh:=rising B (add_pos h.axis h.width)
  apply (((hb.const_add 1).mul hd).sub ((hh.sub hd).const_mul (K P))).congr_deriv
  simp only [curve0 B h.root,gain,K];ring
theorem rate_width:HasDerivAt (fun t=>w (curve P r B t) (ride P r B t).2) (slopeW P r B) 0:=by
  have hb:=rateB (P:=P) (r:=r) B
  have hd:=rateD (P:=P) (r:=r) B
  have hr:=rateR (P:=P) (r:=r) B
  apply ((hb.add (hr.pow 2)).sub (hd.mul hr)).congr_deriv
  simp only [ride0 B h.root,curve0 B h.root,slopeW,Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
theorem rate_disc:HasDerivAt (fun t=>D (curve P r B t)) (slopeD P B) 0:=by
  have ha:=rateA (P:=P) (r:=r) B
  have hb:=rateB (P:=P) (r:=r) B
  have hh:=rising B (add_pos h.axis h.width)
  apply ((hh.pow 2).sub ((ha.const_mul 4).mul hb)).congr_deriv
  simp only [curve0 B h.root,slopeD,Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
theorem rate_unit:HasDerivAt (fun t=>unit (curve P r B t)) (slopeU P B) 0:=by
  simp only [unit,fixed]
  have ha:=rateA (P:=P) (r:=r) B
  have hb:=rateB (P:=P) (r:=r) B
  have hd:=rateD (P:=P) (r:=r) B
  have hh:=rising B (add_pos h.axis h.width)
  apply (((ha.mul_const ((K P)^2)).sub ((hd.mul hh).mul_const (K P))).add (hb.mul (hd.pow 2))).congr_deriv
  simp only [curve0 B h.root,slopeU,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
end Chambers.Sct.Hold
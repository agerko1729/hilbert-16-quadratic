import InletRide261

/-! A polynomial deformation fixing the four equilibria
    divides the lower active trace by a controlled factor. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet) (t r:ℝ)
def ice (r:ℝ):Sheet:=(((1-r)^2*a.q,a.u),a.2)
def driftU:=(1-a.u)*a.q*(a.v+a.w-a.u-1)
def cool (t r:ℝ):=(1-r)*a.atTrace a.u t+(1-r)^2*a.driftU-(1-a.u)*(1+a.u)
def thaw (t r:ℝ):Steps:=(a.ice r,a.cool t r)
def slopeU:Coeff:=![0,a.driftU,-a.driftU-a.Δ,a.q,a.driftU+a.B-1,a.C,0,0,0,0,0,0]
theorem cthaw:Continuous (a.thaw t):=by unfold thaw ice cool;fun_prop
theorem startU:a.thaw t 0=(a,t):=by
  have he:a.cool t 0=t:=by unfold cool atTrace B driftU;ring
  simp [thaw,ice,he,q,u]
theorem transferU:(a.ice r).atTrace a.u (a.cool t r)=(1-r)*a.atTrace a.u t:=by
  simp only [ice,cool,atTrace,B,driftU,q,u,v,w];ring
theorem sweepU:(a.ice r).σ (a.cool t r)=(1-r)*a.atTrace a.u t+
    (1-r)^2*((1-a.u)*a.q*(a.w-a.u))-a.u*(a.v-a.u):=by
  simp only [ice,cool,σ,B,driftU,q,u,v,w];ring
theorem curveU:out (a.thaw t r)=a.F t + r • a.melt t + r^2 • a.slopeU:=by
  funext i;fin_cases i <;> simp [out,thaw,ice,cool,F,melt,lost,slopeU,atTrace,B,C,Δ,driftU,q,u,v,w] <;>ring
theorem meltU:(a.ice r).melt (a.cool t r)=(1-r) • (a.melt t+(2*r) • a.slopeU):=by
  funext i;fin_cases i <;> simp [ice,cool,melt,lost,slopeU,atTrace,B,C,Δ,driftU,q,u,v,w] <;>ring
theorem dilU (hr:r<1):HasDerivAt (out ∘ a.thaw t) ((1-r)⁻¹ • (a.ice r).melt (a.cool t r)) r:=by
  rw [a.meltU,inv_smul_smul₀ (sub_pos.mpr hr).ne']
  have he:out ∘ a.thaw t=fun r=>a.F t + r • a.melt t + r^2 • a.slopeU:=funext (a.curveU t)
  rw [he]
  simpa using ((((hasDerivAt_id' r).smul_const (a.melt t)).const_add (a.F t)).fun_add
    (((hasDerivAt_id' r).fun_pow 2).smul_const a.slopeU))
variable {a t r}
theorem Warm.thaws (h:Warm (a.thaw t r)) (hk:Hot (a.thaw t r)) (hr:r<1):Push (a.thaw t) r:=by
  refine ⟨_,a.dilU t r hr,fun x hx=>?_⟩
  have hn:(a.ice r).σ (a.cool t r)≠0:=by rcases hk.2.2.2 with h|h;exact h.1.ne';exact h.1.ne
  obtain ⟨b,hb⟩:=hk.2.1.melts hk.1 hn h.1.le hx
  refine ⟨(1-r)⁻¹*b,?_⟩
  change fderiv ℝ Hit.D (out (a.thaw t r),x) ((1-r)⁻¹ • ((a.ice r).melt (a.cool t r),b))<0
  rw [map_smul,smul_eq_mul];exact mul_neg_of_pos_of_neg (inv_pos.mpr (sub_pos.mpr hr)) hb
end Sheet
end Chambers.Sct.Inlet

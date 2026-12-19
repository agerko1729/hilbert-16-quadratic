import JettyModel261
import JettyRim261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
open Ascend.Basin (Area Patch code form)
open Ascend.Basin.Turn (central)
variable {p:Params} {r:ℝ}
variable {x y:ℝ}
def Scales (r:ℝ) (f g:Coeff):Prop:=∀ x:Plane, vel g (r • x)=r^2 • vel f x
theorem Scales.hit (h:Scales r f g) (hr:0<r)
    (hx:(field f).FirstHit (markRay 0) (launch 0 y) (launch 0 x)):
    (field g).FirstHit (markRay 0) (launch 0 (r*y)) (launch 0 (r*x)):=by
  obtain ⟨T,hT,w,ha,hb,hv,he⟩:=hx
  refine ⟨T/r,div_pos hT hr,fun t=>r • w (t*r),?_,?_,?_,?_⟩
  · simp only [zero_mul,ha,scale_launch]
  · simp only [div_mul_cancel₀ _ hr.ne',hb,scale_launch]
  · intro t ht
    have hk:HasDerivAt (fun t:ℝ=>t*r) r t:=by simpa using (hasDerivAt_id t).mul_const r
    have hh:=((hv (t*r) ⟨mul_nonneg ht.1 hr.le,(le_div_iff₀ hr).mp ht.2⟩).scomp t hk).const_smul r
    rw [field_eval,h]
    simp only [Function.comp_def,field_eval,smul_smul] at hh
    rw [pow_two]
    exact hh
  intro t ht hh
  apply he (t*r) ⟨mul_pos ht.1 hr,(lt_div_iff₀ hr).mp ht.2⟩
  obtain ⟨u,hu,hk⟩:=hh
  refine ⟨r⁻¹*u,mul_pos (inv_pos.mpr hr) hu,?_⟩
  rw [←scale_launch,hk,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
theorem Scales.prior (h:Scales r f g) (hr:0<r) (hx:Prior (field f) 0 D) (hJ:J≤r*D):
    Prior (field g) 0 J:=by
  obtain ⟨L,hL,hv⟩:=hx
  refine ⟨r*L,hJ.trans_lt (mul_lt_mul_of_pos_left hL hr),?_⟩
  intro x hx
  obtain ⟨y,hy,hn,he⟩:=hv (x/r) ⟨div_pos hx.1 hr,(div_le_iff₀ hr).mpr (hx.2.trans_eq (mul_comm r L))⟩
  exact ⟨r*y,mul_pos hr hy,fun ha=>hn (mul_left_cancel₀ hr.ne' ha),
    by simpa only [mul_div_cancel₀ _ hr.ne'] using h.hit hr he⟩
end Chambers.Jetty
import HoldReturn261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall
open Chambers.Affine
variable (m r s z:ℝ)
def form:Base:=(((1+s-r*m,s+r*m+m^2),(2*m+r-r*m^2,2*m+r)),z)
def n (m:ℝ):=1+m^2
theorem npos:0<n m:=by unfold n;positivity
theorem root:(form m r s z).cubic r=0:=by unfold form Base.cubic Base.a Base.b Base.h Base.d;ring
theorem axis:Rich.m (form m r s z) r=m:=by unfold Rich.m form Base.d;ring
theorem surplus:Rich.surplus (form m r s z) r=0:=by
  unfold Rich.surplus Rich.m Rich.u Rich.w form Base.d Base.b Base.a;ring
theorem width:Rich.w (form m r s z) r=s-r*m+m^2:=by unfold Rich.w form Base.d Base.b;ring
theorem active:Rich.cap (form m r s z) r=1+s+r*m:=by unfold Rich.cap Rich.L form Base.a Base.d;ring
theorem trace:Glide.K (form m r s z)=(2*m+r)*m+3*s:=by unfold Glide.K form Base.a Base.b;ring
theorem disc:Rich.D (form m r s z)=(n m)^2*r^2-4*s*(n m+s):=by
  unfold Rich.D n form Base.h Base.a Base.b;ring
def left (m s t y:ℝ):=m*t*(t-1)-(n m+s*t)*y
def right (m r s t y:ℝ):=t*(1-t)+(m+r*t)*y-s*y^2
def unframe (m t y:ℝ):Plane:=(t+m*y,y)
theorem speed (p:Plane): vel (form m r s z).W p=
    unframe m (left m s (Rich.Z m p) p.2) (right m r s (Rich.Z m p) p.2):=by
  ext <;>simp [vel,hom,Base.W,form,Base.a,Base.b,Base.h,Base.d,SecWeak.S,unframe,left,right,Rich.Z,n] <;>ring
theorem coord (t y:ℝ):Rich.Z m (unframe m t y)=t:=by simp [Rich.Z,unframe]
variable {P:Base} {f:Coeff} {m r s z}
theorem back (hr:P.cubic r=0) (hs:Rich.surplus P r=0):P=form (Rich.m P r) r (P.a-1+r*Rich.m P r) P.z:=by
  have hu:Rich.u P r=(Rich.m P r)^2:=sub_eq_zero.mp hs
  have he:=scale_mark hr;rw [hu] at he
  have hd:P.d=2*Rich.m P r+r:=by unfold Rich.m;ring
  unfold Rich.u Rich.w at hu
  rw [hd] at hu he
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · change P.a=1+(P.a-1+r*Rich.m P r)-r*Rich.m P r;ring
      change P.b=P.a-1+r*Rich.m P r+r*Rich.m P r+(Rich.m P r)^2
      linear_combination hu
    exact Prod.ext he hd
  rfl
theorem pivot (h:Stop f (form m r s z) r):0<n m+s ∧ 0<m*s:=by
  have hc:=h.gate
  have hh:=h.toShut.contrary h.height
  rw [axis] at hh
  rw [active] at hc
  have ht:0<2*m+r:=h.time
  have hp:=h.push
  rw [Rich.pressure_eq,trace] at hp
  change 0< -((2*m+r)*m+3*s)*r-(2*m+r) at hp
  refine ⟨by unfold n;linarith only [hc,hh,sq_nonneg m],?_⟩
  rcases mul_neg_iff.mp hh with ⟨hr,hm⟩|⟨hr,hm⟩
  · apply mul_pos_of_neg_of_neg hm
    by_contra! he
    nlinarith only [hp,mul_pos ht hc,mul_nonneg he (sub_pos.mpr (hm.trans hr)).le]
  apply mul_pos hm
  by_contra! he
  nlinarith only [hp,mul_pos ht hc,mul_nonneg_of_nonpos_of_nonpos he (sub_neg.mpr (hr.trans hm)).le]
end Chambers.Sct.Hold.Wall
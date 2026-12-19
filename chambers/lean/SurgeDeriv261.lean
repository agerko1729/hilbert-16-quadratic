import SurgeContinuity261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}

def dx' (q C:ℝ) (r:Slice):= -3*q*e q C r
def dy' (q C:ℝ) (r:Slice):= -3*C*(1+K r)
def dz' (q C:ℝ) (r:Slice):= -j q C r-(1-4*q*C)*K r*clock q-2*(1+K r)*e q C r
def dh' (q C:ℝ) (r:Slice):=(1+2*q)*(j q C r+K r*clock q)
def s' (q C:ℝ) (r:Slice):=(dx' q C r-dh' q C r)/(K r-1)
def k' (q C:ℝ) (r:Slice):=dx' q C r+(1+K r)*s' q C r
def step (r:Slice) (t:ℝ):Arc:=(r,t)
abbrev at₀ (r:Slice) (f:Arc→ℝ) (d:ℝ):=HasDerivAt (f ∘ step r) d 0
theorem derivatives (q C:ℝ) (r:Slice):
    at₀ r (X q C) (dx' q C r) ∧ at₀ r (Y q C) (dy' q C r) ∧
    at₀ r (Z q C) (dz' q C r) ∧ at₀ r (H q C) (dh' q C r):=by
  have ht:=hasDerivAt_id' (0:ℝ)
  have hu:HasDerivAt (A q C) 0 0:=by
    convert ((ht.pow 2).const_mul (q*C)).const_add 1 using 1 <;> first | rfl | simp
  have hk:HasDerivAt (fun t=>B q C t^2) 0 0:=by
    convert (((ht.pow 2).const_mul (q*C)).const_sub 1).pow 2 using 1 <;> first | rfl | simp
  have he:B q C 0^2≠0:=by simp [B]
  have hc:at₀ r (front q C) (-1):=by
    convert (hu.sub ht).div hk he using 1 <;> first | rfl | simp [A,B]
  have hb:at₀ r (back q C) 1:=by
    convert ht.div hk he using 1 <;> first | rfl | simp [B]
  have h₁:at₀ r (one q C) (-q*e q C r):=by
    convert ((ht.mul_const q).mul_const (e q C r)).const_sub (1+K r) using 1 <;> first | rfl | simp
  have h₂:at₀ r (two q C) (-C*(1+K r)):=by
    convert ((ht.mul_const C).mul_const (1+K r)).const_sub (e q C r) using 1 <;> first | rfl | simp
  have a:=hc.mul h₁
  have b:=hc.mul h₂
  have c:=hb.mul h₂
  have d:=hb.mul h₁
  have c₁:=(hc.mul_const (j q C r)).sub (((hb.const_mul (1-4*q*C)).mul_const (K r)).mul_const (clock q))
  have c₂:=(hb.mul_const (j q C r)).add (((hc.add (hb.const_mul 2)).mul_const (K r)).mul_const (clock q))
  refine ⟨?_,?_,?_,?_⟩
  · exact ((a.sub (c.const_mul (2*q))).add d).congr_deriv (by simp [dx',front,back,A,B,one,two,step];ring)
  · exact ((b.add c).sub (d.const_mul (2*C))).congr_deriv (by simp [dy',front,back,A,B,one,two,step];ring)
  · have h:=(((((c₁.sub (a.mul c)).sub (b.mul d)).add ((c.pow 2).const_mul q)).sub (c.mul d)).add ((d.pow 2).const_mul C))
    exact h.congr_deriv (by simp [dz',front,back,A,B,one,two,step];ring)
  exact ((c₂.sub (c.mul d)).const_mul (1+2*q)).congr_deriv (by norm_num [dh',back,B,one,two,step])
end Sweep
end Chambers.Rock.Surge
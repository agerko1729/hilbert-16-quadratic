import SkiesHavenQuay261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
open Fence.Two (quartic value)
variable {p:Params} {x y:ℝ}
def root (p:Params) (x:ℝ):Plane:=(p.xNull x,x)
theorem derivative (hx:x≠0) (hr:p.R x=0):HasDerivAt (quartic p) (-x*p.field.det (root p x)) x:=by
  have he:=((hasDerivAt_id' x).pow 2).mul (FourCycles.Confinement.slope_deriv p hx)
  have hg:quartic p =ᶠ[𝓝 x] (fun u=>u^2*p.R u):=by
    filter_upwards [eventually_ne_nhds hx] with y hy using value hy
  apply (he.congr_of_eventuallyEq hg).congr_deriv
  rw [hr,root,FourCycles.Confinement.det_eq p hx];dsimp;ring
theorem four_D (r:Coast.Row p) (x:ℝ):HasDerivAt (quartic p)
    (p.C*((x-r.c)*(x-r.d)*((x-r.a)+(x-r.b))+(x-r.a)*(x-r.b)*((x-r.c)+(x-r.d)))) x:=by
  have he:=fun z=>(hasDerivAt_id' x).sub_const z
  have hf:=(((((he r.a).const_mul p.C).mul (he r.b)).mul (he r.c)).mul (he r.d))
  rw [funext r.quad]
  apply hf.congr_deriv
  dsimp;ring
theorem signs (r:Coast.Row p) (h:p.C<0):0<p.field.det (root p r.a) ∧ 0<p.field.det (root p r.c) ∧
    0<p.field.det (root p r.d):=by
  have h₁:=r.ab.trans r.bc
  have h₂:=r.right.trans r.top
  have ha:=h₁.trans r.right
  have eq (u:ℝ) (hu:u≠0) (hr:p.R u=0):=(derivative hu hr).unique (four_D r u)
  refine ⟨?_,?_,?_⟩
  · apply pos_of_mul_pos_right _ (neg_pos.mpr ha).le
    rw [eq _ ha.ne r.ra,sub_self,zero_add,zero_mul,zero_mul,add_zero]
    exact mul_pos_of_neg_of_neg h (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr h₁) (sub_neg.mpr (h₁.trans h₂))) (sub_neg.mpr r.ab))
  · apply pos_of_mul_pos_right _ (neg_pos.mpr r.right).le
    rw [eq _ r.right.ne r.rc,sub_self,zero_mul,zero_mul,zero_add,zero_add]
    exact mul_pos_of_neg_of_neg h (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr r.bc)) (sub_neg.mpr h₂))
  apply pos_of_mul_neg_right _ (neg_nonpos.mpr r.top.le)
  rw [eq _ r.top.ne' r.rd,sub_self,mul_zero,zero_mul,zero_add,add_zero]
  exact mul_neg_of_neg_of_pos h (mul_pos (mul_pos (sub_pos.mpr (h₁.trans h₂))
      (sub_pos.mpr (r.bc.trans h₂))) (sub_pos.mpr h₂))
theorem equilibrium (hx:x≠0) (hr:p.R x=0):p.field.eval (root p x)=0:=by
  rw [root,p.field_nullcline hx,hr];rfl
end Chambers.Skies.Median.Haven
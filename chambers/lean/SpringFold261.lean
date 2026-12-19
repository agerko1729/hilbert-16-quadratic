import SpringAdverse261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
variable (h:Dock f p M N m) (hr:Ray p r)
def l₁ (m z:Plane):=z.1-m.1+m.1/m.2*(z.2-m.2)
def l₂ (p:Raw) (r:ℝ) (m z:Plane):= -lip r m*(z.1-m.1-r*(z.2-m.2))-side p r m*(z.2-m.2)
include h in
theorem tall₁ (hy:0<z.2):(vel p.make z).2/z.2=l₁ m z+p.g*(z.2-m.2)^2/(m.2^2*z.2):=by
  have hu:=congrArg Prod.snd h.zero
  simp [vel,hom,Raw.make,l₁] at hu ⊢
  rw [show p.g= -m.1*m.2 by linarith only [hu]]
  have hm:=h.up
  field_simp;ring
include h hr in
theorem tall₂ (ha:0<side p r z):
    side p r m*feeMain p r z/side p r z=l₂ p r m z+fee p r*(side p r z-side p r m)^2/
      (beta p r^2*side p r m*side p r z):=by
  let b:=beta p r
  let v:=side p r z
  let u:=side p r m
  have hb:0<b:=hr.2.2
  have hu:0<u:=depth h hr
  have hv:0<v:=ha
  have he:feeMain p r z=(v*bend p r z+fee p r)/b^2:=(eq_div_iff (pow_ne_zero _ hb.ne')).mpr
    ((mul_comm ..).trans (factor hr))
  have hd:bend p r z=bend p r m+p.q*(v-u)-b^2*(z.2-m.2):=by unfold v u b bend cross;ring
  have hh:fee p r= -(u*bend p r m):=eq_neg_of_add_eq_zero_right (split hr h.zero)
  have hj:l₂ p r m z= -lip r m*(v-u)/b-u*(z.2-m.2):=by
    rw [show v-u=b*(z.1-m.1-r*(z.2-m.2)) by unfold v u b side;ring]
    unfold l₂;field_simp;ring
  change u*feeMain p r z/v=l₂ p r m z+fee p r*(v-u)^2/(b^2*u*v)
  rw [he,hd,hj,hh,show bend p r m= -b*lip r m-p.q*u from orient h.flat]
  field_simp;ring
include h hr in
theorem kills:Chambers.det p.make m*tr p.make z+tall p m r*l₁ m z+spin p m*l₂ p r m z=0:=by
  have hv:=h.flat
  have he:tr p.make z=alpha p*(z.1-m.1)+p.B*(z.2-m.2):=by
    simp [alpha,tr,Raw.make] at hv ⊢
    linear_combination hv
  have hj:=length hr h.flat
  have hm:=h.up
  rw [he,tall,l₂,l₁,show side p r m=(lip r m^2+Chambers.det p.make m)/m.2 from
    (eq_div_iff hm.ne').mpr ((mul_comm ..).trans hj)]
  unfold spin lip;field_simp;ring
end Slope
end Chambers.Rock.Spring
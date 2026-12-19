import SpringSlopeRay261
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
def D (p:Raw) (r:ℝ):=p.d*r+p.e
def weight (p:Raw) (r:ℝ):=beta p r*p.d+2*p.q*D p r
def cross (p:Raw) (r u:ℝ):=weight p r-beta p r^2*u
def bend (p:Raw) (r:ℝ) (z:Plane):=p.q*side p r z+cross p r z.2
def fee (p:Raw) (r:ℝ):=p.q*D p r^2+beta p r*p.d*D p r+beta p r^2*(p.j-r*p.g)
def lip (r:ℝ) (z:Plane):=z.1+r*z.2
theorem fee_t (p:Raw) (r N t:ℝ):fee (slide p N t) r=fee p r+t*p.B*(-cross p r N+t*p.q*p.B):=by
  unfold fee cross weight D beta slide;dsimp;ring
theorem split (h:Ray p r) (he:vel p.make z=0):side p r z*bend p r z+fee p r=0:=by
  have hv:0=(vel p.make z).1-r*(vel p.make z).2:=by simp [he]
  have ha: (vel p.make z).1-r*(vel p.make z).2=p.q*(z.1-r*z.2)^2+p.d*(z.1-r*z.2)+
      p.j-r*p.g-side p r z*z.2:=by
    simp [Raw.make,vel,hom,side,beta]
    linear_combination -z.2^2*h.2.1
  rw [ha] at hv
  unfold bend cross weight fee D side at *
  linear_combination -(beta p r)^2*hv
theorem balance (h:Ray p r) (he:side p r z=0):beta p r*det p.make z=cross p r z.2*lip r z:=by
  have hu:det p.make z=(p.d+2*p.q*(z.1-r*z.2)-beta p r*z.2)*lip r z+side p r z*z.2:=by
    simp [det,Raw.make,side,beta,lip]
    linear_combination 2*z.2^2*h.2.1
  rw [hu,he,zero_mul,add_zero]
  unfold side at he
  unfold cross weight D
  linear_combination (2*p.q*lip r z)*he
theorem trace (he:side p r z=0):beta p r*tr p.make z=cross p r z.2+beta p r*lip r z:=by
  unfold side beta at he
  simp [tr,Raw.make,cross,weight,D,beta,lip]
  linear_combination 2*p.q*he
theorem center (h:Ray p r) (hq:p.q<0) (he:fee p r=0) (hu:side p r m≥0)
    (hz:vel p.make m=0) (hd:0<det p.make m) (ht:0≤tr p.make m):0<cross p r m.2:=by
  have hb:=h.2.2
  rcases hu.eq_or_lt with hu|hu
  · rcases mul_pos_iff.mp ((balance h hu.symm) ▸ mul_pos hb hd) with hv|hv
    · exact hv.1
    have hr:=trace hu.symm
    linarith only [hr,mul_nonneg hb.le ht,mul_neg_of_pos_of_neg hb hv.2,hv.1]
  have hv:=split h hz
  rw [he,add_zero,mul_eq_zero] at hv
  have hw:=hv.resolve_left hu.ne'
  unfold bend at hw;linarith only [hw,mul_neg_of_neg_of_pos hq hu]
theorem down (h:Ray p r) (hz:x<y):cross p r y<cross p r x:=
  sub_lt_sub_left (mul_lt_mul_of_pos_left hz (sq_pos_of_pos h.2.2)) _
end Slope
end Chambers.Rock.Spring
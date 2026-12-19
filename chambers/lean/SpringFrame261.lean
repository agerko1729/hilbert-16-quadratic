import SpringDock261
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
def alpha (p:Raw):=1+2*p.q
def spin (p:Raw) (z:Plane):=p.B*z.2-alpha p*z.1
def tall (p:Raw) (m:Plane) (r:ℝ):=spin p m*lip r m-alpha p*Chambers.det p.make m
def feeMain (p:Raw) (r:ℝ) (z:Plane):=(vel p.make z).1-r*(vel p.make z).2
include hr in
theorem factor:beta p r^2*feeMain p r z=side p r z*bend p r z+fee p r:=by
  have ha: (vel p.make z).1-r*(vel p.make z).2=p.q*(z.1-r*z.2)^2+p.d*(z.1-r*z.2)+
      p.j-r*p.g-side p r z*z.2:=by
    simp [Raw.make,vel,hom,side,beta]
    linear_combination -z.2^2*hr.2.1
  rw [feeMain,ha]
  unfold bend cross weight fee D side;ring
include hr in
theorem length (he:tr p.make m=0):m.2*side p r m=lip r m^2+Chambers.det p.make m:=by
  simp [side,lip,beta,Raw.make,Chambers.det,tr] at he ⊢
  linear_combination -(m.1+r*m.2)*he-2*m.2^2*hr.2.1
include h hr in
theorem depth:0<side p r m:=pos_of_mul_pos_right
  ((length hr h.flat).symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) h.pos) h.up.le
theorem orient (he:tr p.make m=0):bend p r m= -beta p r*lip r m-p.q*side p r m:=by
  simp [tr,Raw.make] at he
  unfold bend cross weight D side lip
  unfold beta
  linear_combination ((1-2*p.q)*r-p.B)*he
include h in
theorem turns:spin p m=gate N p.B M:=by
  have he:=h.flat
  simp [tr,Raw.make] at he
  unfold spin alpha gate
  rw [h.seat] at he ⊢
  linear_combination -he+h.family.law.first
include h in
theorem source_base:m=base p M:=Prod.ext (by rw [(h.family.root h.zero).2.1,h.seat];rfl) h.seat
theorem vertical (hy:0<y):vel p.make (base p y)=(well p y,0):=by
  refine Prod.ext rfl ?_
  simp [base,eqX,vel,hom,Raw.make,hy.ne']
def stripe (p:Raw) (r y:ℝ):=beta p r*(-p.g-r*y^2)-D p r*y
theorem stripe_eq (hy:0<y):stripe p r y=y*side p r (base p y):=by
  unfold stripe side D base eqX;dsimp;field_simp
include hr in
theorem edge (hy:0<y) (he:stripe p r y=0):beta p r^2*well p y=fee p r:=by
  rw [stripe_eq hy] at he
  have ha:side p r (base p y)=0:=(mul_eq_zero.mp he).resolve_left hy.ne'
  have ht:=factor (z:=base p y) hr
  simpa [feeMain,vertical hy,ha] using ht
end Slope
end Chambers.Rock.Spring